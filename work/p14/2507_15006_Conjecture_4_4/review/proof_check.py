"""Independent recheck (PROOF review), written from the definitions; does not import the author's scripts,
except that coverage.py is run as a black box to obtain witnesses, each rechecked here by brute force."""
import sys
def inv(S, N):
    """semigroup = S (subset of [0,N)) together with all integers >= N."""
    mem=lambda x: x>=N or x in S
    small=sorted(S); assert 0 in S and all(mem(a+b) for a in small for b in small)
    gaps=[x for x in range(N) if x not in S]; F=max(gaps); m=min([x for x in small if x]+[N])
    # integers -N-m..F are tested as pseudo-Frobenius; adding l > F-x always lands in S
    pf=[x for x in range(-N-m,F+1) if not (x>=0 and mem(x))
        and all((x+l>=0 and mem(x+l)) for l in range(1,F-x+1) if mem(l))]
    # minimal generators are <= F+m: x>F+m equals m+(x-m)
    gens=[x for x in range(1,F+m+1) if mem(x) and not any(mem(a) and mem(x-a) for a in range(1,x))]
    return dict(g=len(gaps),F=F,m=m,pf=pf,t=len(pf),gens=gens,leaf=max(gens)<=F)
def bound(g): q,r=divmod(g,4); return [2*q-1,2*q-1,2*q,2*q+1][r]
def closed(gens,N):
    s={0}
    for x in range(1,N):
        if any(x-a in s for a in gens if a<=x): s.add(x)
    return s
if __name__!="__main__": sys.argv=["x"]
S34={0,26,27,29,31,32}|set(range(39,51)); S33={0,25,26,28,30,31}|set(range(38,49))
for S,N in ((S34,52),(S33,50)):
    r=inv(S,N); print(r,"bound",bound(r['g']))
    assert r['leaf'] and r['t']>bound(r['g'])
    T=closed(r['gens'],300); assert T=={x for x in range(300) if x in S or x>=N}   # generators regenerate it
# sanity check on small known cases: <3,7,8> has descendants; <3,4,5> type 2
print(inv({0,3},6)['gens'] , inv({0},3)['t'])
if len(sys.argv)>1:
    from ast import literal_eval
    seen=set()
    for l in open(sys.argv[1]):
        g,rest=l.split(' ',1); g=int(g); t,b,k,h,D=literal_eval(rest); m=2*h+2
        S={0,m}|{m+d for d in D}|set(range(m+h+1,m+2*h+1)); r=inv(S,2*m)
        assert r['leaf'] and r['g']==g and r['t']==t>bound(g); seen.add(g)
    print("genera with brute-force verified family witness:",len(seen),"missing 34..399:",[g for g in range(34,400) if g not in seen])
