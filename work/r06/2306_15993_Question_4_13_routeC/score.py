# for each non-ample domain and fixed pair (a,c): gamma = #squares (k a)x(k' c); stairs at a and at c
import sys
from collections import Counter
H={}
for fn in sys.argv[1:]:
  for l in open(fn):
    D=l.split(); S=set(D); n=len(D[0]); al=sorted(D[0])
    pos=[{x:i for i,x in enumerate(o)} for o in D]
    for a in al:
      for c in al:
        if a==c or not all(p[a]<p[c] for p in pos): continue
        def sw(o,i): return o[:i]+o[i+1]+o[i]+o[i+2:]
        g=0; st={a:0,c:0}
        for o in D:
            m={x:[i for i in range(n-1) if x in o[i:i+2] and sw(o,i) in S] for x in (a,c)}
            for i in m[a]:
                for j in m[c]:
                    if abs(i-j)>1: g+=1
            for x in (a,c):
                if len(m[x])==2: st[x]+=1
        H.setdefault((g/4,)+tuple(sorted((st[a],st[c]))),[]).append((len(D)-n*(n-1)//2-1,n,a,c,l.strip()))
for k in sorted(H,key=lambda k:(k[0],k[1]*k[2],k[1]+k[2]))[:14]:
    v=sorted(H[k]); print(k,len(v),v[0])
