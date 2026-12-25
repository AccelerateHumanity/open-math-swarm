from sympy import primefactors
def f(n): return n+1+sum(p for p in primefactors(n) if p<n)
starts=[1,393,412,668,932]
import sys
LIM=int(float(sys.argv[1]))
seqs={}
for s in starts:
    x=s; L=[]
    while x<=LIM:
        L.append(x); x=f(x)
    seqs[s]=L; print(s,len(L),L[:12],L[-1],flush=True)
for i in starts:
  for j in starts:
    if i<j:
      c=set(seqs[i])&set(seqs[j])
      print(i,j,min(c) if c else None)
