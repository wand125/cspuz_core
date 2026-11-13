#!/usr/bin/env python3
"""Interleaved, sequential comparison of the saved before/after release drivers."""
import argparse, datetime, hashlib, json, os, re, statistics, subprocess, time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
p = argparse.ArgumentParser()
p.add_argument("--rounds", type=int, default=15)
p.add_argument("--max-load", type=float, default=7)
p.add_argument("--output", default="timings.json")
p.add_argument("--after-first", action="store_true")
a = p.parse_args()
boards = json.loads((ROOT / "boards.json").read_text())
binaries = {k: ROOT / ("numlin_sat_cube-" + k) for k in ["before", "after"]}
result = dict(started=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    rounds=a.rounds, max_load=a.max_load, after_first=a.after_first, cpus=os.cpu_count(),
    binaries={k:dict(path=str(v.relative_to(ROOT)), sha256=hashlib.sha256(v.read_bytes()).hexdigest()) for k,v in binaries.items()},
    load_waits=[], runs=[], summary=[])
def save():
    (ROOT / a.output).write_text(json.dumps(result, indent=2) + "\n")
for board in boards:
    # First run of each binary warms caches and is retained as raw data.
    for repetition in range(a.rounds + 1):
        for version in (["after", "before"] if a.after_first else ["before", "after"]):
            while os.getloadavg()[0] > a.max_load:
                result["load_waits"].append(dict(time=time.time(), load=os.getloadavg()))
                save()
                print("Waiting for load:", os.getloadavg(), flush=True)
                time.sleep(15)
            load = os.getloadavg()
            t = time.perf_counter()
            out = subprocess.run([str(binaries[version]), "--threads", "4", board["url"]], capture_output=True, timeout=180)
            wall = time.perf_counter()-t
            stdout = out.stdout.decode(); stderr = out.stderr.decode()
            match = re.search(r"^elapsed: ([0-9.]+)(ns|µs|ms|s)$", stdout, re.M)
            elapsed = float(match[1]) * {"ns":1e-9,"µs":1e-6,"ms":1e-3,"s":1}[match[2]] if match else None
            row = dict(board=board["name"], version=version, repetition=repetition, warmup=repetition==0,
                load_1m=load[0], load_after_1m=os.getloadavg()[0], wall_seconds=wall, driver_seconds=elapsed,
                exit_code=out.returncode, stdout=stdout, stderr=stderr)
            result["runs"].append(row); save()
            assert out.returncode == 0 and elapsed is not None, row
            print(board["name"], version, repetition, f"{wall:.6f}s", flush=True)
    runs = [r for r in result["runs"] if r["board"]==board["name"] and not r["warmup"]]
    med = {k:statistics.median(r["wall_seconds"] for r in runs if r["version"]==k) for k in binaries}
    driver = {k:statistics.median(r["driver_seconds"] for r in runs if r["version"]==k) for k in binaries}
    result["summary"].append(dict(board=board["name"], wall_medians=med,
        change_percent=(med["after"]/med["before"]-1)*100, driver_medians=driver,
        driver_change_percent=(driver["after"]/driver["before"]-1)*100))
    save(); print(result["summary"][-1], flush=True)
result["finished"]=datetime.datetime.now(datetime.timezone.utc).isoformat(); save()
