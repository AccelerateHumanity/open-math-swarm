# Sanity check (random points mod a prime) of every finite claim used in the proof, for small s and d.
# G(s): path 0..2s-1, hubs A,B; A ~ even i and 2s-1, B ~ odd i and 0.  Then add d-2 cone vertices.
import random, itertools, sys
P=(1<<61)-1
def rank(rows):
    piv={}; r=0
    for row in rows:
        row=dict(row)
        while row:
            c=min(row)
            if c in piv:
                f=row[c]
                for k,x in piv[c].items():
                    y=(row.get(k,0)-f*x)%P
                    if y: row[k]=y
                    else: row.pop(k,None)
            else:
                inv=pow(row[c],-1,P); piv[c]={k:x*inv%P for k,x in row.items()}; r+=1; break
    return r
def rk(E,p,d):
    R=[]
    for i,j in E:
        row={}
        for k in range(d):
            x=(p[i][k]-p[j][k])%P
            row[(i,k)]=x; row[(j,k)]=(-x)%P
        R.append(row)
    return rank(R)
def G(s,d):
    t=2*s; A,B=t,t+1; E=set()
    for i in range(t-1): E.add((i,i+1))
    for i in range(t):
        if i%2==0 or i==t-1: E.add((i,A))
        if i%2==1 or i==0: E.add((i,B))
    n=t+2
    for c in range(d-2):
        for i in range(n): E.add((i,n))
        n+=1
    return n,E
for s,d in [(4,2),(5,2),(4,3),(4,4),(5,3)]:
    n,E=G(s,d); r=d*n-d*(d+1)//2
    p=[[random.randrange(P) for _ in range(d)] for _ in range(n)]
    assert len(E)==r==rk(E,p,d)
    deg=[sum(v in e for e in E) for v in range(n)]
    assert all(abs(a-b)!=1 for a in deg for b in deg)
    non=[f for f in itertools.combinations(range(n),2) if f not in E]
    for f in non:
        for e in E:
            assert rk((E-{e})|{f},p,d)==r
    v,w=1,4
    T={e for e in E if w not in e}|{tuple(sorted((w,(set(e)-{v}).pop()))) for e in E if v in e}
    assert len(T)==r==rk(T,p,d)
    dt=[sum(x in e for e in T) for x in range(n)]
    assert any(x not in deg for x in dt)
    print("ok s",s,"d",d,"n",n,"degrees",sorted(set(deg)),"nonedges",len(non)); sys.stdout.flush()
