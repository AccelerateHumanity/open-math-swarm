# direct transcription of the Lean definition; brute force for x<=250
from functools import lru_cache
import sys; sys.setrecursionlimit(10**6)
N=251; T=[[0]*N for _ in range(N)]
for s in range(2*N-1):
    for x in range(max(0,s-N+1),min(s,N-1)+1):
        y=s-x
        if x==0 or y==0: continue
        fb=set()
        for i in range(min(x,y)):
            c=T[x-1-i][y]
            if c==T[x][y-1-i]==T[x-1-i][y-1-i]: fb.add(c)
        T[x][y]=next((c for c in range(min(x,y)) if c not in fb),min(x,y))
assert (T[1][1],T[2][1],T[3][3])==(1,0,2)
M=0;first={}
for x in range(N):
    for y in range(x):
        assert T[x][y]==T[y][x] and T[x][y]<=M
        first.setdefault(('off',T[x][y]),(x,y))
    d=set(T[y][y] for y in range(x) if T[x][y]==T[y][y])
    assert T[x][x]==next(c for c in range(x+1) if c not in d)
    first.setdefault(('diag',T[x][x]),x); M=max(M,T[x][x])
print("ok",first)
