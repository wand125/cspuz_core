#!/usr/bin/env python3
"""Compare deterministic handmade cases, normalizing only elapsed time fields."""
import hashlib, json, re, subprocess
from pathlib import Path
ROOT = Path(__file__).resolve().parent

def encode(cells):
    data = ""
    blanks = 0
    for cell in cells:
        if not cell:
            blanks += 1
            if blanks == 20:
                data += "z"
                blanks = 0
        else:
            if blanks:
                data += "0123456789abcdefghijklmnopqrstuvwxyz"[15+blanks]
                blanks = 0
            data += f"{cell:x}" if cell < 16 else f"-{cell:02x}"
    if blanks:
        data += "0123456789abcdefghijklmnopqrstuvwxyz"[15+blanks]
    return data

def normalize(text):
    text = re.sub(r"\d+\.\d+(?:ns|µs|ms|s)\b", "<time>", text)
    text = re.sub(r"(?<=elapsed )\d+(?:\.\d+)?(?= s|s\b)", "<time>", text)
    text = re.sub(r"(?<=time )\d+\.\d+(?= s)", "<time>", text)
    return text

cases = [
    ("generated-lanes-20", "p?numlin/20/20/" + encode([y+1 if x in (0,19) else 0 for y in range(20) for x in range(20)]), []),
    ("handmade-cross", "p?numlin/3/3/1g2i2g1", []),
    ("invalid-recurse", "p?numlin/3/3/1g12g23g3", ["--dfs-recurse", "1"]),
]
rows = []
for name, url, extra in cases:
    for threads in ["1", "4"]:
        outputs = {}
        for version in ["before", "after"]:
            binary = ROOT / f"numlin_sat_cube-{version}"
            out = subprocess.run([str(binary), "--threads", threads, *extra, url],capture_output=True,timeout=30)
            outputs[version] = dict(code=out.returncode, stdout=out.stdout.decode(), stderr=out.stderr.decode(),
                sha256=hashlib.sha256(binary.read_bytes()).hexdigest())
        a, b = outputs.values()
        row = dict(name=name, threads=threads, outputs=outputs, exit_equal=a["code"]==b["code"],
            stdout_equal=normalize(a["stdout"])==normalize(b["stdout"]),
            stderr_equal=normalize(a["stderr"])==normalize(b["stderr"]))
        rows.append(row)
        assert row["exit_equal"] and row["stdout_equal"] and row["stderr_equal"], row
(ROOT / "cli-equivalence.json").write_text(json.dumps(rows,indent=2) + "\n")
print("CLI equivalence passed:", len(rows))
