import re,sys
from collections import Counter,defaultdict
src=open('/home/user/open-math-swarm/work/q01/lean/Arxiv_2402_04572_ThomassenChord/Zhan.lean').read()
g=lambda n:int(re.search(r'def '+n+r' : ℕ := (0x[0-9a-f]+)',src).group(1),16)
big,dig,parT,depT=map(g,('big','dig','parT','depT'))
N=[(1,18,35),(0,2),(0,3),(4,6),(0,5),(0,7),(8,10),(9,27),(11,36),(12,14),(13,36),(15,36),(16,36),(17,19),(0,20),(0,21),(22,24),(0,23),(0,25),(26,28),(29,36),(30,32),(31,36),(33,36),(34,36)]
A=[set() for _ in range(62)]
def e(a,b):A[a].add(b);A[b].add(a)
for i in range(36):e(i,i+1)
for j,n in enumerate(N):
  for a in n:e(37+j,a)
print('order,size',len(A),sum(map(len,A))//2)
L=[{b for b in range(62) if big>>(62*a+b)&1} for a in range(62)]
print('lean graph == listed graph',L==A)
print('outside nbrs of path vertices',{i:len([w for w in A[i] if w>36]) for i in range(37)})
nb=lambda v:[1,38,39,41,42,51,52,54,55] if v==0 else [(dig>>(18*v+6*k))%64 for k in range(3)]
print('nb covers',all(A[v]<=set(nb(v))|set() for v in range(62) if v!=36))
def comps(rem):
  V=[v for v in range(62) if v not in rem];s={V[0]};st=[V[0]]
  while st:
    for w in A[st.pop()]:
      if w not in s and w not in rem:s.add(w);st.append(w)
  return len(s)==len(V)
print('connected, and after each deletion',comps(set()),all(comps({v}) for v in range(62)))
# separating pairs -> is it 3-connected? no (degree 2)
print('min deg',min(map(len,A)))
par=lambda s,v:(parT>>6*(62*s+v))%64
dep=lambda s,v:(depT>>6*(62*s+v))%64
print('tree cert',all(v==s or v==(1 if s==0 else 0) or (par(s,v)<62 and par(s,v)!=s and par(s,v) in A[v] and dep(s,par(s,v))<dep(s,v)) for s in range(63) for v in range(62)))
# method 1 DFS (iterative)
cnt=Counter();nodes=0
st=[(0,1,0)]
while st:
  v,M,l=st.pop();nodes+=1
  if v==36:cnt[l]+=1;continue
  for w in A[v]:
    if not M>>w&1:st.append((w,M|1<<w,l+1))
print('DFS paths',sum(cnt.values()),'max len',max(cnt),'num longest',cnt[max(cnt)],'nodes',nodes)
print(sorted(cnt.items()))
# method 2: edge-by-edge frontier DP (simpath), counts by length
order=sorted(range(62),key=lambda v:v if v<37 else sum(N[v-37])/len(N[v-37]))
pos={v:i for i,v in enumerate(order)}
E=sorted({(min(pos[a],pos[b]),max(pos[a],pos[b])) for a in range(62) for b in A[a]})
s,t=pos[0],pos[36]
last={};first={}
for i,(a,b) in enumerate(E):
  for v in(a,b):first.setdefault(v,i);last[v]=i
states={((),()):Counter({0:1})} # mate: dict vertex->mate (self=untouched,-1=interior)
states={():Counter({0:1})}
for i,(a,b) in enumerate(E):
  new=defaultdict(Counter)
  for key,c in states.items():
    m=dict(key)
    for v in(a,b):
      if first[v]==i:m[v]=v
    opts=[(m,0)]
    if m[a]!=-1 and m[b]!=-1 and m[a]!=b:
      ok=all(m[v]==v for v in(a,b) if v in(s,t))
      if ok:
        q=dict(m);x,y=m[a],m[b]
        if a!=x:q[a]=-1
        if b!=y:q[b]=-1
        q[x]=y;q[y]=x
        opts.append((q,1))
    for q,d in opts:
      q=dict(q);good=True
      # s,t remain in the frontier for ever
      for v in(a,b):
        if last[v]==i and v not in(s,t):
          if q[v] not in(-1,v):good=False
          del q[v]
      if not good:continue
      k=tuple(sorted(q.items()))
      for l,n in c.items():new[k][l+d]+=n
  states=new
res=Counter()
for k,c in states.items():
  if dict(k)=={s:t,t:s}:res+=c
print('DP agrees',res==cnt,'max',max(res),'total',sum(res.values()))
