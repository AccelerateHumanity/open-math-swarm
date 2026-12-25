# Exact DP for ex_H(n,C_K). Sets of path lengths are bitmasks (lengths 0..K-1).
# state of a rooted plane subtree (root v, first leaf a, last leaf b): (P(v,a),P(v,b),P(a,b))
# partial state at r with some children: (P(r,a),P(r,b),P(a,b) avoiding r,P(a,b) all)
import sys
K=int(sys.argv[1]); N=int(sys.argv[2]); X=(26,48,32); M=(1<<K)-1
def add(A,B):
    r=0;i=0
    while B:
        if B&1: r|=A<<i
        B>>=1;i+=1
    return r&((1<<(K+1))-1)
def ext(p,t):
    ra,rb,q,w=p; va,vb,ab=t
    if add(rb,va)>>(K-2)&1: return None
    return ((ra|add(va,q)<<2)&M,(vb<<1|add(rb,ab)<<1)&M,(add(q,ab)<<1)&M,(add(w,ab)<<1|add(ra,vb)<<1)&M)
def start(t):
    va,vb,ab=t; return (va<<1&M,vb<<1&M,ab,ab)
leaf=(1,1,1)
# T[n]: state -> (maxleaves, tree); S[k][n]: partial states with k(=1,2,>=3) children, n vertices incl. r
T=[{} for _ in range(N+1)]; S=[None]+[[{} for _ in range(N+1)] for _ in range(3)]
T[1][(leaf,False)]=(1,'.')
def put(D,s,l,t):
    s=(s,'*' in t)
    if s not in D or D[s][0]<l: D[s]=(l,t)
best={}
for n in range(2,N+1):
    for (t,_),(l,x) in T[n-1].items(): put(S[1][n],start(t),l,x)
    for m in range(1,n-1):          # last child has m vertices, partial n-m
        for (t,_),(l,x) in T[m].items():
            for k in (1,2,3):
                for (p,_),(l2,y) in S[k][n-m].items():
                    e=ext(p,t)
                    if e: put(S[min(3,k+1)][n],e,l+l2,y+x)
    for k in (2,3):
        for ((ra,rb,q,w),_),(l,x) in S[k][n].items(): put(T[n],(ra,rb,w),l,('*(' if (ra,rb,w)==X and '*' not in x else '(')+x+')')
    for ((ra,rb,q,w),_),(l,x) in S[3][n].items():
        if '*' in x and not w>>(K-1)&1 and l>best.get(n,(0,))[0]: best[n]=(l,x)
    if n in best:
        L,x=best[n]; I=n-L
        print(n,'L',L,'I',I,'e',n-1+L,'2L-3I',2*L-3*I,'VIOL' if 5*L>3*(n-1) else '',len(T[n]),x,flush=True)
    else: print(n,'none',len(T[n]),flush=True)
