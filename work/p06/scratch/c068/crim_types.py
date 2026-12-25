"""Is 'Grundy value = 1' (misere/normal) a function of the run-pair list with entries capped (1,2,3,2',..)?"""
import sys; sys.path.insert(0,'/home/user/open-math-swarm/work/p06/scratch/c068')
from crim_pairs import *
from collections import defaultdict
N=int(sys.argv[1]) # boundary length bound
def lists(n):
    if n==0: yield (); return
    for a in range(1,n):
        for b in range(1,n-a+1):
            for r in lists(n-a-b): yield ((a,b),)+r
def cap(x,c): return x if x<=c else c-1+((x-c+1)%2)
def info(p):
    L=0
    while L<len(p) and A(p[L]): L+=1
    R=0
    while R<len(p) and B(p[-1-R]): R+=1
    return L,R
for name,g,mx in (("misere",gm,9),("normal",gn,9)):
    for c in (2,3,4):
        D=defaultdict(set)
        E=defaultdict(set)
        for n in range(2,N+1):
            for p in lists(n):
                v=g(p)==1; D[tuple((cap(a,c),cap(b,c)) for a,b in p)].add(v)
        print(name,"cap",c,"types",len(D),"ambiguous",sum(len(s)>1 for s in D.values()),[k for k,s in D.items() if len(s)>1][:3],flush=True)
    cnt=Counter(); one=Counter()
    for n in range(2,N+1):
        for p in lists(n):
            cnt[n%2]+=1; one[n%2]+=g(p)==1
    print(name,"total by parity",cnt,"value1",one)
    print("value-1 even plen:",[p for n in range(2,N+1,2) for p in lists(n) if g(p)==1][:25])
    print("max value",max(g(p) for p in lists(N)))
