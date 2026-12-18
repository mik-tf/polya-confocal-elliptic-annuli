#!/usr/bin/env python3
"""Pass 17 Goal 1 coverage check: every elementary h piece in [0.03025, 0.25] at mu1 = 0.5
must have certified k bands (from CERTIFIED or STOPPED runs) covering [0, K*(tail box)]."""
import sys
rows = [l.rstrip("\n").split("\t") for l in open(sys.argv[1])]
R = []
for r in rows:
    a = r[7].split()  # 0.5 MU2 Kmax P Kstart SMAX BTOL 0.5 WMU2
    R.append((float(a[8]) - 0.5, float(a[1]) - 0.5, float(a[4]), float(r[6]), int(a[2])))
pts = sorted(set([x[0] for x in R] + [x[1] for x in R]))
bad, worst, npieces = 0, 0.0, 0
for lo, hi in zip(pts, pts[1:]):
    if hi - lo < 1e-11:
        continue
    cov = [x for x in R if x[0] <= lo + 1e-13 and x[1] >= hi - 1e-13]
    if not cov:
        print("NO BOX", lo, hi); bad += 1; continue
    npieces += 1
    K = max(x[4] for x in cov)
    bands = sorted((x[2], x[3]) for x in cov)
    reach = 0.0
    for s, e in bands:
        if s > reach:
            break
        reach = max(reach, e)
    if reach < K:
        print("GAP h=[%.9f,%.9f] reach %.3f < K* %d" % (lo, hi, reach, K)); bad += 1
print("pieces", npieces, "h range", pts[0], pts[-1], "bad", bad)
widths = sorted(x[1] - x[0] for x in R)
print("min box width %.3e" % widths[0])
