"""Brute-force check of the semigroups printed by ../cpsearch.py (file given as argument)."""
import sys,re
f=sys.argv[1]
from proof_check import inv,bound
ok=[]
for l in open(f):
    M=re.match(r"(\d+) FOUND m (\d+) S \[(.*)\]",l)
    if M:
        g,m=int(M[1]),int(M[2]); r=inv({0,m}|{m+int(i) for i in M[3].split(',')},2*m)
        print(g,r['g'],r['t'],bound(g),r['leaf']); ok+= [g] if r['g']==g and r['leaf'] and r['t']>bound(g) else []
print("verified counterexample genera",ok)
