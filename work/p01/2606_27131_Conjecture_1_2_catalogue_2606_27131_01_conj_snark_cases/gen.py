# relabel the graph, print the data used in solution.lean
import random,re
src=open(__file__.replace('gen.py','order.py')).read()
S=re.search(r'S="(.*?)"',src).group(1)
E0=[tuple(map(int,e.split('-'))) for e in S.split()]
r=random.Random(2)
def cn(o,E,mc,forb):
    pos={v:i for i,v in enumerate(o)}
    d=[sum(v in e for e in E) for v in o]
    pre=[sorted(pos[w] for e in E if v in e for w in e if w!=v and pos[w]<pos[v]) for v in o]
    x=[];cnt=0
    def go(c):
        nonlocal cnt
        i=len(x)
        if i==25:return
        for k in range(2):
            cnt+=1
            if k and forb and d[i]==2: continue
            c2=c+sum(x[j]!=k for j in pre[i])
            if c2<=mc:x.append(k);go(c2);x.pop()
    go(0);return cnt,pre
b=(10**9,)
for _ in range(300):
    o=[r.randrange(25)]
    while len(o)<25:
        L=[v for v in range(25) if v not in o];r.shuffle(L)
        o.append(max(L,key=lambda v:sum(v in e and (e[0] in o or e[1] in o) for e in E0)))
    a,pre=cn(o,E0,2,0);c,_=cn(o,E0,3,1)
    if a+c<b[0]:b=(a+c,o,pre)
print("nodes",b[0]);o=b[1];pre=b[2];pos={v:i for i,v in enumerate(o)}
Eo=[(3, 16), (16, 17), (0, 16), (3, 13), (2, 3), (13, 22), (13, 20), (17, 20), (5, 20), (15, 17), (2, 15), (11, 15), (1, 2), (0, 1), (1, 18), (0, 9), (4, 5), (5, 21), (18, 23), (18, 19), (4, 19), (4, 10), (10, 23), (21, 23), (10, 11), (7, 11), (14, 22), (22, 24), (12, 14), (8, 14), (9, 12), (6, 12), (6, 24), (6, 7), (7, 8)]
assert sorted(Eo)==sorted(tuple(sorted(e)) for e in E0)
E=[tuple(sorted((pos[a],pos[b]))) for a,b in Eo]
epre=[[i-1-j for j in range(i) if set(E[i])&set(E[j])] for i in range(35)]
def solve(skip,k):
    c={}
    def go(i):
        if i==35:return True
        if i==skip:return go(i+1)
        for x in range(k):
            if all(c.get(j)!=x for j in range(i) if set(E[i])&set(E[j])):
                c[i]=x
                if go(i+1):return True
                del c[i]
        return False
    return [c.get(i,0) for i in range(35)] if go(0) else None
assert solve(None,3) is None
print("eu",[e[0] for e in E]);print("ev",[e[1] for e in E])
print("mask",[sum(1<<w for e in E if v in e for w in e if w!=v) for v in range(25)])
print("epre",epre);print("vpre",[[i-1-j for j in p] for i,p in enumerate(pre)])
print("deg2",[v for v in range(25) if sum(v in e for e in E)==2])
print("col4",solve(None,4))
print("cols",[sum(x*4**i for i,x in enumerate(solve(e,3))) for e in range(35)])
print("orig labels",o)
