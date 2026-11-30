"""Largest gap between consecutive terms, per octave. Usage: gaps.py terms_1e14.csv (github.com/cubres/erdos-954-computations)."""
import csv, math, sys

best, prev = {}, 0
with open(sys.argv[1]) as f:
    for row in csv.DictReader(f):
        a = int(row["value"])
        if prev > 1:
            k = prev.bit_length() - 1
            best[k] = max(best.get(k, (0, 0)), (a - prev, prev))
        prev = a
print("octave  start           gap           gap/start  log gap / log start")
for k, (g, p) in sorted(best.items()):
    print(f"{k:6d}  {p:<15d} {g:<13d} {g / p:.5f}    {math.log(g) / math.log(p):.3f}")
