# convert patterns to switch vectors s_t (t odd mod 2m): arcs C->P for j<s_t
import sys
from collections import Counter
sp=set()
for l in open(sys.argv[1]):
    if l.startswith('total'): continue
    pat=l.split()[1:]; n0=len(pat); L=len(pat[0]); 
    s=[]
    for t in range(0,L):
        col=[pat[j][(t-j)%L] for j in range(n0)]
        if '.' in col: continue
        k=0
        while k<n0 and col[k]=='<': k+=1
        assert all(c=='>' for c in col[k:]); s.append(k)
    m=len(s); sp.add(min(tuple(s[i:]+s[:i]) for i in range(m)))
print(len(sp),sorted(sp))
