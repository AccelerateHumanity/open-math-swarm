import sys
from sympy import factorint
def f(n): return n+1+sum(p for p in factorint(n) if p<n)
starts=[1,393,412,668,932]
LIM=int(float(sys.argv[1]))
cur={s:s for s in starts}
# advance smallest each time and check collisions
import heapq
seen={}
h=[(s,s) for s in starts]; heapq.heapify(h)
cnt=0
while h:
    x,s=heapq.heappop(h)
    if x in seen and seen[x]!=s:
        print("MERGE",s,seen[x],x,flush=True); 
        continue
    seen[x]=s
    if x>LIM: print("done",s,x,flush=True); continue
    heapq.heappush(h,(f(x),s)); cnt+=1
    if cnt%2000==0: print(cnt,x,flush=True); seen={k:v for k,v in seen.items() if k>=x}
