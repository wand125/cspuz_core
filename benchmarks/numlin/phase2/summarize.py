#!/usr/bin/env python3
"""Pool every measured trial from the two predeclared, opposite-order batches."""
import json, statistics
from pathlib import Path
ROOT = Path(__file__).resolve().parent
names = ["timings-forward.json", "timings-reverse.json"]
batches = [json.loads((ROOT / name).read_text()) for name in names]
assert all(b.get("finished") for b in batches), "Both batches must complete"
assert batches[0]["binaries"] == batches[1]["binaries"], "Binary versions differ"
result = dict(binaries=batches[0]["binaries"], batches=names, max_load=batches[0]["max_load"],
    cpus=batches[0]["cpus"], load_waits=[], runs=[], summary=[])
for name, batch in zip(names, batches):
    result["load_waits"].extend(dict(batch=name, **row) for row in batch["load_waits"])
    result["runs"].extend(dict(batch=name, **row) for row in batch["runs"])
for board in json.loads((ROOT / "boards.json").read_text()):
    runs = [r for r in result["runs"] if r["board"] == board["name"] and not r["warmup"]]
    med = {k:statistics.median(r["wall_seconds"] for r in runs if r["version"]==k) for k in ["before","after"]}
    driver = {k:statistics.median(r["driver_seconds"] for r in runs if r["version"]==k) for k in ["before","after"]}
    counts = {k:sum(r["version"]==k for r in runs) for k in ["before","after"]}
    assert counts == {"before":30,"after":30}, counts
    result["summary"].append(dict(board=board["name"], count=counts, wall_medians=med,
        change_percent=(med["after"]/med["before"]-1)*100, driver_medians=driver,
        driver_change_percent=(driver["after"]/driver["before"]-1)*100))
(ROOT / "timings.json").write_text(json.dumps(result,indent=2) + "\n")
for row in result["summary"]:
    print(row)
