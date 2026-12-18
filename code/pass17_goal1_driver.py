#!/usr/bin/env python3
"""Pass 17 Goal 1 driver: adaptive h-box / k-band finite window marches at mu1 = 0.5.

Plan mode (O2): for each Pass 16 tail box [hl, hh] with tail start K*, run
  p16 0.5 MU2 Kmax P Kstart 1e6 1e-8 0.5 WMU2
with MU2 = 0.5 + hh (+1e-12 at outer edges), WMU2 = 0.5 + hl (-1e-12 at outer edges).
If the march STOPs at k = kc, the band [Kstart, kc] is kept and both h halves
restart at Kstart' = floor(kc) - 1 (overlap, no gap). Every executed command is
written to the plan file; replay mode reruns exactly those commands with another
binary so O0 and O2 outputs can be compared byte for byte.
Usage: plan BIN PLANFILE OUTDIR  |  replay BIN PLANFILE OUTDIR  (8 workers)
"""
import sys, subprocess, re, math, os
from concurrent.futures import ThreadPoolExecutor

TAIL = [(0.03025,0.03125,1592),(0.03125,0.034375,1973),(0.034375,0.0375,1746),
 (0.0375,0.040625,1576),(0.040625,0.04375,1452),(0.04375,0.046875,1351),
 (0.046875,0.05,1270),(0.05,0.05625,1497),(0.05625,0.0625,1283),(0.0625,0.06875,1133),
 (0.06875,0.075,1043),(0.075,0.08125,773),(0.08125,0.0875,688),(0.0875,0.09375,619),
 (0.09375,0.1,564),(0.1,0.1125,794),(0.1125,0.125,666),(0.125,0.1375,564),
 (0.1375,0.15,492),(0.15,0.1625,443),(0.1625,0.175,395),(0.175,0.1875,361),
 (0.1875,0.2,329),(0.2,0.2125,305),(0.2125,0.225,286),(0.225,0.2375,267),
 (0.2375,0.25,254)]
EDGE = 1e-12

def fmt(x):
    return repr(float(x))

def cmd_for(binp, hl, hh, kst, kmax, outer_lo, outer_hi):
    mu2 = 0.5 + hh + (EDGE if outer_hi else 0.0)
    wmu2 = 0.5 + hl - (EDGE if outer_lo else 0.0)
    P = int(7.5 * kmax) + 64
    return [binp, "0.5", fmt(mu2), str(kmax), str(P), str(kst), "1e6", "1e-8", "0.5", fmt(wmu2)]

def run(args, out):
    with open(out, "w") as f:
        subprocess.run(["nice", "-n", "19"] + args, stdout=f, check=True)
    with open(out) as f:
        txt = f.read()
    m = re.search(r"^CERTIFIED: .* <= k <= ([0-9.]+)", txt, re.M)
    if m:
        return ("C", float(m.group(1)))
    m = re.search(r"^STOPPED .* certified only for [0-9.]+ <= k <= ([0-9.]+)", txt, re.M)
    if m:
        return ("S", float(m.group(1)))
    return ("E", 0.0)

def plan(binp, planfile, outdir):
    jobs = [(hl, hh, 0, K, True, True, 0) for (hl, hh, K) in TAIL]
    rows, n = [], 0
    with ThreadPoolExecutor(8) as ex:
        while jobs:
            futs = []
            for j in jobs:
                hl, hh, kst, K, ol, oh, d = j
                out = os.path.join(outdir, "g1_%04d.txt" % n); n += 1
                args = cmd_for(binp, hl, hh, kst, K, ol, oh)
                futs.append((j, out, args, ex.submit(run, args, out)))
            nxt = []
            for j, out, args, fu in futs:
                st, kc = fu.result()
                hl, hh, kst, K, ol, oh, d = j
                rows.append((os.path.basename(out), hl, hh, kst, K, st, kc, " ".join(args[1:])))
                if st == "S":
                    if d >= 12 or kc <= kst:
                        print("GIVE UP", j, kc); continue
                    k2 = max(0, int(math.floor(kc)) - 1)
                    hm = 0.5 * (hl + hh)
                    nxt.append((hl, hm, k2, K, ol, False, d + 1))
                    nxt.append((hm, hh, k2, K, False, oh, d + 1))
                elif st == "E":
                    print("ERROR", j)
            jobs = nxt
            print("round done, next", len(jobs), flush=True)
    with open(planfile, "w") as f:
        for r in rows:
            f.write("%s\t%.10g\t%.10g\t%d\t%d\t%s\t%.6f\t%s\n" % r)

def replay(binp, planfile, outdir):
    rows = [l.rstrip("\n").split("\t") for l in open(planfile)]
    with ThreadPoolExecutor(8) as ex:
        fs = [ex.submit(run, [binp] + r[7].split(), os.path.join(outdir, r[0])) for r in rows]
        for f in fs:
            f.result()
    print("replayed", len(rows))

if __name__ == "__main__":
    mode, binp, planfile, outdir = sys.argv[1:5]
    os.makedirs(outdir, exist_ok=True)
    (plan if mode == "plan" else replay)(binp, planfile, outdir)
