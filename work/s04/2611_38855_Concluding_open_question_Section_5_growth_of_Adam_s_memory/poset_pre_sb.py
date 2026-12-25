# Search for a poset P on 2k elements (two per color) with
# (A) no chain meets every color
# (B) for each color i a chain meets every color except i
# (C) for all i != j some element of color i is below no element of color j
import sys, itertools
from pysat.solvers import Cadical153
k=int(sys.argv[1]); n=2*k
cnt=[0]
def new():
    cnt[0]+=1; return cnt[0]
le={(u,v):new() for u in range(n) for v in range(n) if u!=v}
inc={}
cl=[]
pre=[new() for u in range(n)]
for (u,v),x in le.items(): cl.append([-x,-pre[u],pre[v]])

for u in range(n):
    for v in range(u+1,n):
        x=new(); inc[(u,v)]=inc[(v,u)]=x
        cl.append([-x,-le[u,v]]); cl.append([-x,-le[v,u]]); cl.append([x,le[u,v],le[v,u]])
        cl.append([-le[u,v],-le[v,u]])
for u,v,w in itertools.permutations(range(n),3):
    cl.append([-le[u,v],-le[v,w],le[u,w]])
e=lambda i,s:2*i+s
# (A)
for x in itertools.product([0,1],repeat=k):
    cl.append([inc[e(i,x[i]),e(j,x[j])] for i in range(k) for j in range(i+1,k)]+[-pre[e(i,x[i])] for i in range(k)])
# (B)
for i in range(k):
    y={l:new() for l in range(k) if l!=i}
    others=[l for l in range(k) if l!=i]
    for a,b in itertools.combinations(others,2):
        for s1 in (0,1):
            for s2 in (0,1):
                lits=[y[a] if s1==0 else -y[a], y[b] if s2==0 else -y[b]]
                # y=True means side 1
                cl.append(lits+[-inc[e(a,s1),e(b,s2)]])
                cl.append(lits+[pre[e(a,s1)]])
# (C)
for i in range(k):
    for j in range(k):
        if i==j: continue
        z=[new(),new()]
        cl.append(z)
        for s in (0,1):
            cl.append([-z[s],-le[e(i,s),e(j,0)]]); cl.append([-z[s],-le[e(i,s),e(j,1)]])
# symmetry breaking: chain C_k is a_1<a_2<...<a_{k-1}
for i in range(k-2):
    cl.append([le[e(i,0),e(i+1,0)]])
if 'pre' in globals():
    for i in range(k-1): cl.append([pre[e(i,0)]])
S=Cadical153(bootstrap_with=cl)
r=S.solve()
print("k",k,"SAT" if r else "UNSAT")
if r:
    m=set(l for l in S.get_model() if l>0)
    name=lambda u:("a" if u%2==0 else "b")+str(u//2+1)
    rel=[(name(u),name(v)) for (u,v),x in le.items() if x in m]
    import json
    d={'k':k,'rel':rel}
    if 'pre' in globals(): d['pre']=[name(u) for u in range(n) if pre[u] in m]
    json.dump(d,open(f'sol_{"pre" if "pre" in globals() else "basic"}_{k}.json','w'))
    print(rel); print('pre',[name(u) for u in range(n) if pre[u] in m])
