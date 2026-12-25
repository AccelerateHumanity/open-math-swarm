# finite analogue: I={0..m-1}, |X|=2^m > sum_{i<m}2^i ; check every lemma of the partition-tree argument
import random
def pick(col,n,S):
    for z in range(n):
        if all(z!=a and col[a][z]==t for a,t in S): return z
    return 0
def br(col,n,y,m):
    p=[]
    for _ in range(m): p.append(pick(col,n,{(a,col[a][y]) for a in p}))
    return p
random.seed(1);tests=0;mx=0
for m in range(1,7):
    n=2**m
    for t in range(300 if m<5 else 60):
        q=random.random()
        col=[[False]*n for _ in range(n)]
        for a in range(n):
            for b in range(a): col[a][b]=col[b][a]=random.random()<q
        B=[br(col,n,y,m) for y in range(n)]
        un=[y for y in range(n) if y not in B[y]]
        assert un
        data=set()
        for y in range(n):
            if y in B[y]:
                f=B[y].index(y); data.add((f,tuple(col[B[y][e]][y] for e in range(f))))
        assert len(data)==n-len(un)      # injectivity of the coding
        for y in un:
            p=B[y]; assert len(set(p))==m
            for e in range(m):
                for x in range(e+1,m): assert col[p[e]][p[x]]==col[p[e]][y]
            R=[e for e in p if col[e][y]]; Q=[e for e in p if not col[e][y]]
            assert all(col[a][b] for a in R for b in R if a!=b)
            assert not any(col[a][b] for a in Q for b in Q if a!=b)
        tests+=1
print("ok",tests)
