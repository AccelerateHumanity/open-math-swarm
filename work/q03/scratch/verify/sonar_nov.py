import sys
def ok(f,m):
    n=len(f)
    if min(f)<0 or max(f)>=m: return False
    for h in range(1,n):
        d=[f[i+h]-f[i] for i in range(n-h)]
        if len(set(d))!=len(d): return False
    return True
P=[p for p in range(3,400) if all(p%q for q in range(2,int(p**.5)+1))]
print(all(ok([i*i%p for i in range(p+1)]+[p+1],p+2) for p in P))
def g(p):
    v=[(x*x+1)%p for x in range(-1,p+2)]; v[1]+=p; v[p+2]+=p; return v
print(all(ok(g(p),p+3) for p in P))
seen=set();bad=[]
for l in open('/home/user/open-math-swarm/work/q03/scratch/Arxiv_1311_1679_SonarSequences/cert890.txt'):
    a,b=l.split(':',1); m=int(a.split()[0]); f=list(map(int,b.replace(',',' ').split()))
    if len(f)!=m or not ok(f,m): bad.append(m)
    seen.add(m)
print(bad,seen==set(range(1,891)))
