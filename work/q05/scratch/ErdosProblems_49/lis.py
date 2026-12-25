import bisect
N=100000
phi=list(range(N+1))
for p in range(2,N+1):
    if phi[p]==p:
        for m in range(p,N+1,p): phi[m]-=phi[m]//p
tails=[];pc=0
isp=[True]*(N+1)
bad=[]
for n in range(1,N+1):
    v=phi[n]
    i=bisect.bisect_left(tails,v)
    if i==len(tails): tails.append(v)
    else: tails[i]=v
    if n>=2 and phi[n]==n-1: pc+=1
    if n>=2 and len(tails)!=pc: bad.append((n,len(tails),pc))
print(bad[:20], len(bad))
