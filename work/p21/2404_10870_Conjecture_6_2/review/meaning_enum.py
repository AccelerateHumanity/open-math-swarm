"""Exhaustive check: min |E(X,V-X)| - 4|X| over all connected finite X containing the identity,
in the quotient Q=F(a,b) and in G=F(a,b)xF(c,d). Expected minimum from the write-up: >= 4."""
def mul(u,v):
    u=list(u)
    for x in v:
        if u and u[-1]==-x:u.pop()
        else:u.append(x)
    return tuple(u)
inv=lambda u:tuple(-x for x in reversed(u))
base=[((1,),()),((1,1),(1,)),((2,),()),((1,2),(2,))]
S=[g for u,v in base for g in((u,v),(inv(u),inv(v)))]
T=[(s[0],()) for s in S]
assert len(set(S))==len(set(T))==8 and ((),()) not in S+T
gm=lambda x,s:(mul(x[0],s[0]),mul(x[1],s[1]))
for name,gens,N in(("Q",T,5),("G",S,5)):
    level={frozenset([((),())])}
    for n in range(1,N+1):
        print(name,"size",n,"sets",len(level),"min boundary-4|X| =",
              min(sum(gm(x,s) not in X for x in X for s in gens) for X in level)-4*n,flush=True)
        if n<N: level={X|{y} for X in level for x in X for s in gens for y in[gm(x,s)] if y not in X}
