#!/usr/bin/env python3
"""Create 20x20 puzzles from seeded backbite-mixed Hamiltonian paths."""
import json, random
from pathlib import Path
boards = []
for seed in [21, 42, 63]:
    r = random.Random(seed)
    n = 20
    path = [(x if y % 2 == 0 else n-1-x, y) for y in range(n) for x in range(n)]
    for _ in range(5000):
        if r.randrange(2):
            path.reverse()
        x, y = path[-1]
        neighbors = [(xx, yy) for xx, yy in [(x-1,y),(x+1,y),(x,y-1),(x,y+1)]
            if 0 <= xx < n and 0 <= yy < n and (xx,yy) != path[-2]]
        if neighbors:
            j = path.index(r.choice(neighbors))
            path[j+1:] = reversed(path[j+1:])
    cells = [0] * 400
    start = pair = 0
    while start < 400:
        end = min(400, start + r.randint(12, 30))
        if 400-end == 1:
            end = 400
        pair += 1
        for x, y in [path[start], path[end-1]]:
            cells[y*n+x] = pair
        start = end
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
    boards.append(dict(name=f"generated-backbite-{seed}", seed=seed, width=20,
        height=20, url=f"p?numlin/20/20/{data}", cells=cells))
Path(__file__).with_name("boards.json").write_text(json.dumps(boards,indent=2) + "\n")
