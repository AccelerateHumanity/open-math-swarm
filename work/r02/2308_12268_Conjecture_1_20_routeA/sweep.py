import subprocess
from math import comb
from lp import words
cs=[]
for r in range(3,8):
    for m in range(3,12):
        for d in range(2,30):
            n=r*m+d
            if comb(n,r*m)*m<=6_000_000 and comb(n,r)<60000: cs.append((comb(n,r*m)*m,r,m,n))
for c,r,m,n in sorted(cs):
    for w in words(r):
        # skip exactly solved cases: alternating pattern
        if all(w[i]!=w[i+1] for i in range(r-1)): continue
        t=4+c/60000
        print(subprocess.run(["./rwls",str(r),str(m),str(n),''.join(map(str,w)),str(t),"1"],capture_output=True,text=True).stdout.strip(),flush=True)
