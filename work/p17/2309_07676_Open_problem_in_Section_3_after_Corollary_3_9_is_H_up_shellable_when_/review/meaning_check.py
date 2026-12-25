"""Independent check (review: meaning). Works from the definitions only."""
from itertools import combinations, permutations
from functools import lru_cache
def sub(X): 
    X=sorted(X); return [frozenset(c) for r in range(len(X)+1) for c in combinations(X,r)]
def cx(V,F):
    H={frozenset()}|{frozenset([v]) for v in V}
    for f in F: H|=set(sub(f))
    return H
def up(V,H): return H|{I|{p} for I in H for p in V if p not in I}
def facets(H,V): return [X for X in H if not any(p not in X and X|{p} in H for p in V)]
def step(prev,B):
    """purity of (union of 2^P, P in prev) n 2^B in dimension |B|-2; exempt if |B|<2"""
    if len(B)<2: return True
    I=[X for X in sub(B) if any(X<=P for P in prev)]
    return all(len(X)==len(B)-1 for X in I if not any(X<Y for Y in I))
def shelling(Fs):
    """exhaustive over all orders (memo on the set of facets used); returns an order or None"""
    Fs=list(Fs); n=len(Fs); full=(1<<n)-1
    bad=set(); 
    def go(mask,order):
        if mask==full: return order
        if mask in bad: return None
        for i in range(n):
            if not mask>>i&1 and (mask==0 or step([Fs[j] for j in order],Fs[i])):
                r=go(mask|1<<i,order+[i])
                if r is not None: return r
        bad.add(mask); return None
    r=go(0,[]); return None if r is None else [''.join(map(str,sorted(Fs[i]))) for i in r]
def P(s): return [frozenset(map(int,w)) for w in s.split()]
# paper's Example 3.10 as a test of the conventions
V=range(1,6);H=cx(V,P('123 345')); print('Ex 3.10  H:',shelling(facets(H,V)),' H^up:',shelling(facets(up(V,H),V)))
# witness
V=range(6);H=cx(V,P('015 012 023 234'));U=up(V,H);F=facets(U,V)
print('H facets',sorted(''.join(map(str,sorted(f))) for f in facets(H,V)),'shelling',shelling(facets(H,V)))
print('H^up facets',sorted(''.join(map(str,sorted(f))) for f in F),'shelling',shelling(F))
# formula (1)
print('formula (1):',all((X in U)==(not X or any(X-{x} in H for x in X)) for X in sub(V)))
# graphs: shellable iff at most one nontrivial component (Section 12 of the paper), n<=5
def ok(n):
    V=range(n);E=[frozenset(c) for c in combinations(V,2)]
    for m in range(1<<len(E)):
        G=[E[i] for i in range(len(E)) if m>>i&1]
        comp=[]
        for e in G:
            t=[c for c in comp if c&e]; comp=[c for c in comp if not c&e]+[frozenset().union(e,*t)]
        if (shelling(facets(cx(V,G),V)) is not None)!=(len(comp)<=1): return False
    return True
print('graph criterion n=1..5:',[ok(n) for n in range(1,6)])
# BRSC example of the write-up
V=range(8);Fl=set([frozenset(),frozenset(V)]+P('267 026 045 012467 03456'))
while True:
    N={a&b for a in Fl for b in Fl}|Fl
    if N==Fl: break
    Fl=N
T={frozenset()} 
@lru_cache(None)
def tr(top): # transversals of chains with greatest element top
    out={frozenset()}
    for A in Fl:
        if A<top:
            for X in tr(A): out|={X|{p} for p in top-A}|{X}
    return frozenset(out)
H=set().union(*[tr(A) for A in Fl])
print('BRSC: singletons',all(frozenset([v]) in H for v in V),'closed',all(X-{x} in H for X in H for x in X),
 'facets',len(facets(H,V)),{len(f) for f in facets(H,V)})
def flats(H): return [X for X in sub(V) if all(I|{p} in H for I in H if I<=X for p in V if p not in X)]
FL=flats(H); print('flats',len(FL))
o=P('01345 02345 01346 02346 01236 01456 02456 01256 03457 03467 02367 12367 23467 04567 02567 12567 24567')
print('order is shelling',set(o)==set(facets(H,V)),all(step(o[:i],o[i]) for i in range(1,len(o))))
U=up(V,H);z=frozenset([1,3,5,7]);L={X-z for X in U if z<=X}
print('link of 1357',sorted(''.join(map(str,sorted(X))) for X in L if not any(X<Y for Y in L)))
# is the Lean witness itself boolean representable? (every face a transversal of a chain of flats)
V=range(6);H=cx(V,P('015 012 023 234'));Fl=set(flats(H))|{frozenset(V)}
tr.cache_clear();J=set().union(*[tr(A) for A in Fl])
print('witness is a BRSC:',H<=J,' faces not represented:',sorted(''.join(map(str,sorted(X))) for X in H-J))
