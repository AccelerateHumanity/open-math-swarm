"""Brute-force check of the construction for small parameters.
V = [k] x Z_P; (i,x)~(j,y) iff y-x in +-{1..p} (i!=j) or +-{1..r} (i=j), r=q-(k-1)p.
Exhaustively decides all FAT l-colourings for every l and every admissible alpha."""
import sys
sys.setrecursionlimit(10000)
def graph(k,p,q,P):
    r=q-(k-1)*p
    S=lambda m:{s*t%P for s in range(1,m+1) for t in(1,-1)}
    V=[(i,x) for x in range(P) for i in range(k)]
    return [[b for b,(j,y) in enumerate(V) if (y-x)%P in (S(p) if i!=j else S(r))] for i,x in V],V
def fat(adj,l,a,d):
    """search for a colouring with exactly a neighbours in each other class, d-(l-1)a in own class"""
    n=len(adj); own=d-(l-1)*a; c=[-1]*n; cnt=[[0]*l for _ in range(n)]
    def ok(v):
        f=sum(c[w]<0 for w in adj[v])
        if c[v]>=0:
            t=[own if i==c[v] else a for i in range(l)]
            return all(cnt[v][i]<=t[i] for i in range(l))
        return any(all(cnt[v][i]<=(own if i==s else a) for i in range(l)) for s in range(l))
    def rec(v,used):
        if v==n: return used==l
        for s in range(min(used+1,l)):
            c[v]=s
            for w in adj[v]: cnt[w][s]+=1
            if ok(v) and all(ok(w) for w in adj[v]) and rec(v+1,max(used,s+1)): return True
            for w in adj[v]: cnt[w][s]-=1
            c[v]=-1
        return False
    return rec(0,0)
def prime(m): return m>1 and all(m%i for i in range(2,m))
for k,p,q in [(1,0,1),(2,1,1),(2,1,2),(2,1,3),(2,2,3),(3,1,2),(3,1,3),(4,1,3)]:
    P=2*q+2
    while not prime(P): P+=1
    adj,V=graph(k,p,q,P); d=2*q
    assert all(len(x)==d for x in adj)
    for v,(i,x) in enumerate(V):
        for j in range(k):
            assert sum(V[w][0]==j for w in adj[v])==(2*p if j!=i else d-(k-1)*2*p)
    seen={0};st=[0]
    while st:
        for w in adj[st.pop()]:
            if w not in seen: seen.add(w);st.append(w)
    assert len(seen)==k*P
    ls=[l for l in range(2,d+2) if any(fat(adj,l,a,d) for a in range(1,d//(l-1)+1))]
    print(f"k={k} alpha={p}/{q} P={P}: l>=2 with a FAT l-colouring: {ls}; max {max(ls+[1])}",flush=True)
    assert max(ls+[1])==k
