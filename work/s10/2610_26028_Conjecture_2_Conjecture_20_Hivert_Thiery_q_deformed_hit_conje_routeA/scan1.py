# scan Sym, Alt, hooks-type blocks for all mu=-s/r, s<r<=n
import subprocess,sys
from math import gcd
H='/root/lab/tmp/hit'
def run(n,md,bl):
    for r in range(2,n+1):
        for s in range(1,r):
            if gcd(r,s)>1: continue
            o=subprocess.run([H,str(md),str(-s),str(r)]+[str(b) for b in bl],capture_output=True,text=True).stdout
            if 'ok' not in o: print(o.strip(),flush=True)
    print('done',n,md,bl,flush=True)
for n in range(2,11):
    run(n,20,[n]); run(n,n*(n-1)//2+10,[-n]); run(n,min(18,n+9),[n-1,1])
    m=(n-1)*(n-2)//2; run(n,m+n+5,[-(n-1),1])
