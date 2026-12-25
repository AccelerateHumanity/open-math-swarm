"""Checks Conjecture 6.1 of arXiv:2511.19833 and the injection used in the proof.
A system is a list N of bitmasks: N[v] = stem of v, or N[v] = all of V when v is the root of nothing.
S is 'good' if every v in S has N[v] & S != 0; good sets are the complements of the members of C."""
import itertools, random, sys
def good(N,S,n): return all(N[v]&S for v in range(n) if S>>v&1)
def phi(N,S,v,pick):
    W=1<<v; u=v
    while not N[u]&(S|W):
        c=[x for x in range(len(N)) if N[u]>>x&1]
        u=pick(c); W|=1<<u
    return S|W,u
def closed(stems,F,n):  # direct definition, independent of the complement reformulation
    return all(A is None or (A&~F) or F>>r&1 for r,A in enumerate(stems))
def check(stems,n,pick):
    full=(1<<n)-1; N=[full if A is None else A for A in stems]
    C=[F for F in range(1<<n) if closed(stems,F,n)]
    G=[S for S in range(1<<n) if good(N,S,n)]
    assert {full^F for F in C}==set(G) and 0 in C and full in C
    nds=2*sum(bin(F).count('1') for F in C)-n*len(C)
    assert nds<=0
    Gs=set(G)
    up=[(S,v) for S in G for v in range(n) if not S>>v&1 and S|1<<v not in Gs]
    down={(T,p) for T in G for p in range(n) if T>>p&1 and T^(1<<p) not in Gs}
    im=[phi(N,S,v,pick) for S,v in up]
    assert len(set(im))==len(im) and set(im)<=down
    assert nds==len(up)-len(down)
    return nds
rnd=random.Random(1)
for n in range(1,5):
    k=z=0
    opts=[[None]+[A for A in range(1,1<<n) if not A>>r&1] for r in range(n)]
    for st in itertools.product(*opts):
        k+=1; z+=check(st,n,min)==0
    print("exhaustive n =",n,"systems",k,"equality",z)
for n in range(5,10):
    k=z=0
    for _ in range(3000 if n<8 else 500):
        q=rnd.random(); st=[]
        for r in range(n):
            if rnd.random()<.1: st.append(None); continue
            A=0
            while not A: A=sum(1<<x for x in range(n) if x!=r and rnd.random()<q*.8+.02)
            st.append(A)
        # the successor may be any function of the vertex; here a fixed random order
        o=list(range(n)); rnd.shuffle(o)
        k+=1; z+=check(st,n,lambda c:min(c,key=o.__getitem__))==0
    print("random n =",n,"systems",k,"equality",z)
