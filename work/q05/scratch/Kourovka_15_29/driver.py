"""Scan every group of order 256 and 512 (p-class 2 excluded by hand for 512) in chunks."""
import subprocess, sys, os
from concurrent.futures import ThreadPoolExecutor
root = sys.argv[1]
def split(n, a, b, s): return [(n, i, min(b, i+s-1)) for i in range(a, b+1, s)]
J = split(256, 1, 56092, 15000) + split(512, 1, 2044, 1100) + split(512, 2046, 60903, 8000)
J += split(512, 67613, 420514, 60000) + [(512, 10494174, 10494213), (512, 10481222, 10493061)]
J += split(512, 6249624, 7532392, 80000)
def run(j):
    out = "out/%d_%d_%d.log" % j
    if os.path.exists(out) and "DONE" in open(out).read(): return
    g = "out/%d_%d_%d.g" % j
    open(g, "w").write('Read("lib.g");\nScan(%d,%d,%d);\n' % j)
    for _ in range(4):
        with open(out, "w") as f:
            subprocess.run(["python3", "/home/user/open-math-swarm/cloud/run.py", "1790", "gap", "-l", root+";", "-q", "-A", g], stdin=subprocess.DEVNULL, stdout=f, stderr=subprocess.STDOUT)
        if "DONE" in open(out).read(): break
    print(j, open(out).read()[-120:], flush=True)
with ThreadPoolExecutor(3) as e: list(e.map(run, J))
