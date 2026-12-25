import math
phi=(1+5**0.5)/2
def smooth(y,N):
    ps=[p for p in range(2,y+1) if all(p%q for q in range(2,p))]
    out=[];k=1
    while len(out)<N:
        m=k
        for p in ps:
            while m%p==0: m//=p
        if m==1: out.append(k)
        k+=1
    return out
def sp(A):
    return len({a+b for a in A for b in A}),len({a*b for a in A for b in A})
A=smooth(7,60); s,p=sp(A); print(max(A),s,p,s+p,60**phi)
best={}
for y in [3,5,7,11,13]:
    for n in range(20,200):
        A=smooth(y,n); s,p=sp(A)
        r=math.log(s+p)/math.log(n)
        if r<phi: 
            best.setdefault(y,[]).append((n,s+p,round(n**phi-(s+p),1),max(A)))
for y in best: print(y,best[y][:5], len(best[y]))
