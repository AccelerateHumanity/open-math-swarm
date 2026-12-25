"""PP_{G,Q} for all connected graphs on at most 8 vertices (nauty geng + floating point HiGHS,
values then recognised as fractions with small denominator).  Not a proof, only a survey."""
import subprocess, shutil, collections
import numpy as np
from itertools import combinations
from fractions import Fraction
from scipy.optimize import linprog
geng=shutil.which("geng") or shutil.which("nauty-geng")
for n in range(2,9):
    pairs=[(i,j) for j in range(1,n) for i in range(j)]
    subs=[set(U) for k in range(2,n+1) for U in combinations(range(n),k)]
    A=np.array([[a in U and b in U for a,b in pairs] for U in subs]+[[v in p for p in pairs] for v in range(n)],float)
    b=np.array([len(U)-1 for U in subs]+[2]*n,float)
    den=collections.Counter(); err=0; tot=0
    for s in subprocess.run([geng,"-cq",str(n)],capture_output=True,text=True).stdout.split():
        bits=[(ord(c)-63>>k)&1 for c in s[1:] for k in range(5,-1,-1)][:len(pairs)]
        idx=[i for i,t in enumerate(bits) if t]
        r=linprog(-np.ones(len(idx)),A_ub=A[:,idx],b_ub=b,method="highs"); assert r.status==0
        f=Fraction(-r.fun).limit_denominator(60); err=max(err,abs(float(f)+r.fun)); den[f.denominator]+=1; tot+=1
    print(n,tot,"graphs; denominators",dict(den),"max rounding error",err,flush=True)
