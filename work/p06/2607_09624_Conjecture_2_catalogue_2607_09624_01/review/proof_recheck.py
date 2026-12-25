"""Independent recheck of the construction in solution.lean (own code; integers only).
1. exact pairwise test of all edges of the straight-line drawing used in the Lean proof;
2. count of induced C_{2k+1} by checking EVERY (2k+1)-subset (small cases) or by growing induced paths with bitmasks;
3. h_k(n) by dynamic programming over all positive compositions, not by the balanced formula;
4. sizes chosen exactly as in the Lean theorem `beats` (optimal sizes for h_k(n), one middle part lowered by 1)."""
from itertools import combinations, permutations, product
from math import prod
def graph(x):
    k=len(x); pos={}
    for i in range(k+1): pos['H',i]=(2*i,0 if i in(0,k) else 2)
    for i in range(k):
        for j in range(x[i]): pos['V',i,j]=(2*i+1,1 if j==0 and i in(0,k-1) else j+2)
    pos['w']=(k,1); E=[(('H',0),('H',k)),('w',('H',0)),('w',('H',k)),('w',('V',0,0)),('w',('V',k-1,0))]
    for i in range(k):
        for j in range(x[i]): E+=[(('H',i),('V',i,j)),(('H',i+1),('V',i,j))]
    return pos,E
def o(a,b,c):
    d=(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]); return (d>0)-(d<0)
def on(a,b,c): return o(a,b,c)==0 and min(a[0],b[0])<=c[0]<=max(a[0],b[0]) and min(a[1],b[1])<=c[1]<=max(a[1],b[1])
def meet(a,b,c,d):
    return (o(a,b,c)*o(a,b,d)<0 and o(c,d,a)*o(c,d,b)<0) or on(a,b,c) or on(a,b,d) or on(c,d,a) or on(c,d,b)
def drawing_ok(pos,E):
    if len(set(pos.values()))<len(pos): return False
    for (a,b) in E:
        if any(v not in(a,b) and on(pos[a],pos[b],pos[v]) for v in pos): return False
    for e,f in combinations(E,2):
        s=set(e)&set(f); assert len(s)<2
        if s:   # share one end: bad only if one free end lies on the other edge (overlap)
            c=s.pop(); a=[v for v in e if v!=c][0]; b=[v for v in f if v!=c][0]
            if on(pos[c],pos[a],pos[b]) or on(pos[c],pos[b],pos[a]): return False
        elif meet(pos[e[0]],pos[e[1]],pos[f[0]],pos[f[1]]): return False
    return True
def adj(V,E):
    ix={v:i for i,v in enumerate(V)}; A=[0]*len(V)
    for a,b in E: A[ix[a]]|=1<<ix[b]; A[ix[b]]|=1<<ix[a]
    return A
def is_cycle(A,S):
    m=sum(1<<v for v in S)
    if any(bin(A[v]&m).count('1')!=2 for v in S): return False
    seen=1<<S[0]
    while True:
        t=seen
        for v in S:
            if seen>>v&1: t|=A[v]&m
        if t==seen: return seen==m
        seen=t
def brute(A,L): return sum(is_cycle(A,S) for S in combinations(range(len(A)),L))
def grow(A,L):
    n=len(A); tot=0
    def rec(first,last,bad,l):   # bad: vertices forbidden as next inner vertex
        nonlocal tot
        c=A[last]&~bad
        if l==L-1: tot+=bin(c&A[first]).count('1'); return
        c&=~A[first]
        while c:
            b=c&-c; c^=b; rec(first,b.bit_length()-1,bad|A[last]|b,l+1)
    for s in range(n):
        low=(1<<(s+1))-1; c=A[s]&~low
        while c:
            b=c&-c; c^=b; rec(s,b.bit_length()-1,low|b,2)
    assert tot%2==0; return tot//2
def h(k,n):
    N=n-k-1; T=[1]+[0]*N
    for _ in range(k): T=[max([y*T[s-y] for y in range(1,s+1)],default=0) for s in range(N+1)]
    return T[N]
def report(k,n,x,tag):
    pos,E=graph(x); assert len(pos)==n; A=adj(list(pos),E); d=drawing_ok(pos,E); assert d
    c=grow(A,2*k+1); f=prod(x)+(x[0]+x[-1]-2)*prod(x[1:-1])
    b=brute(A,2*k+1) if n<=18 and k==3 else None
    assert c>=f and b in(None,c)
    print(tag,'k',k,'n',n,'x',x,'count',c,'subset count',b,'formula',f,'h',h(k,n),'beats',c>h(k,n),flush=True); return c>h(k,n)
for x in product(range(1,5),repeat=3): report(3,sum(x)+5,x,'any')if sum(x)<=8 else None
for n in range(8,18): report(3,n,tuple((n-5+i)//3 for i in range(3)),'balanced')if n>=8 else None
for k,ns in((3,range(20,30)),(4,range(26,32)),(5,range(32,34))):
    for n in ns:     # the Lean choice; all balanced orders of (x_1,x_2,x_k)
        S=n-k-1; q,r=divmod(S,k); base=[q+1]*r+[q]*(k-r)
        for t in sorted(set(permutations(base,3))):
            rest=base[:]; [rest.remove(z) for z in t]
            X=[t[0],t[1]]+rest+[t[2]]; assert prod(X)==h(k,n)
            X[1]-=1; assert report(k,n,tuple(X),'lean')
E10="12 23 14 34 45 06 26 37 67 08 58 78 09 19 59".split()
A=adj(list('0123456789'),[tuple(e) for e in E10]); print('10-vertex example: induced C7',brute(A,7),grow(A,7),'h',h(3,10))
