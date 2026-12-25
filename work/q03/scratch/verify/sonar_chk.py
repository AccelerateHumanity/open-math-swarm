# independent referee check; reads cert, checks definition; checks families directly
import sys,collections
def sonar(f,m):
    n=len(f)
    if any(not(isinstance(v,int) and 0<=v<m) for v in f): return False
    for h in range(1,n):
        if len({b-a for a,b in zip(f,f[h:])})!=n-h: return False
    return True
assert sonar([0,2,1],3) and not sonar([0,1,2],3) and sonar([2,0,0],3)
pr=[p for p in range(3,420) if all(p%d for d in range(2,int(p**.5)+1))]
for p in pr:
    f0=[i*i%p for i in range(p+1)]
    assert sonar(f0,p) and sonar(f0,p+1)
    f1=f0+[p+1]; assert sonar(f1,p+2),p
    f2=[(x*x+1)%p for x in range(-1,p+2)]
    assert f2[1]==1 and f2[p+2]==2
    f2[1]+=p; f2[p+2]+=p; assert len(f2)==p+3 and sonar(f2,p+3),p
print("families ok",len(pr),"primes to",pr[-1])
seen=set();tags=collections.Counter()
for L in open(sys.argv[1]):
    if not L.strip(): continue
    a,b=L.split(':'); m=int(a.split()[0]); f=[int(v) for v in b.replace(',',' ').split()]
    assert len(f)==m and sonar(f,m),m
    seen.add(m); tags[' '.join(a.split()[1:])[:3]]+=1
print("cert ok",seen==set(range(1,891)),len(seen),tags)
