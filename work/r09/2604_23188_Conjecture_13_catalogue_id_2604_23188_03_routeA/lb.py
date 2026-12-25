"""Lower bound L(x) for the number of distinct abelian squares of a word with run lengths x,
from counts by type (number of runs of the factor, first letter); compare with brute force and the conjectured bound."""
import itertools, sys
def F(n): return (n+2)//4
def brute(x):
    w=''.join('ab'[i%2]*k for i,k in enumerate(x)); n=len(w); p=[0]
    for c in w: p.append(p[-1]+(c=='b'))
    S=set()
    for i in range(n):
        for m in range(1,(n-i)//2+1):
            if p[i+2*m]-2*p[i+m]+p[i]==0: S.add(w[i:i+2*m])
    return len(S), len([s for s in S if len(set(s))==1])
def pairs(x,i,j):
    """all (s,t) such that (suffix s of run i)...(prefix t of run j) is an abelian square, by the centre formula"""
    out=set()
    for c in range(i+1,j):
        for s in range(1,x[i]+1):
            for t in range(1,x[j]+1):
                y=[s]+x[i+1:j]+[t]; k=c-i
                O=sum(y[q] for q in range(k) if (q-k)%2)-sum(y[q] for q in range(k+1,len(y)) if (q-k)%2)
                P=sum(y[q] for q in range(k) if (q-k)%2==0)-sum(y[q] for q in range(k+1,len(y)) if (q-k)%2==0)
                if O==0 and (x[c]-P)%2==0 and 1<=(x[c]-P)//2<=x[c]: out.add((s,t))
    return out
def cnt(x,i,j):
    P=pairs(x,i,j)
    # number on the L-shaped lines only (a linear quantity)
    return len(P), len([1 for s,t in P if t==1 or s==1]), len([1 for s,t in P if t==x[j] or s==x[i]])
def bound(x,mode):
    r=len(x); T=sum(max(x[a::2],default=0)//2 for a in (0,1))
    for l in range(3,r+1):
        for f in (0,1):
            best=0
            for i in range(f,r-l+1,2):
                best=max(best,cnt(x,i,i+l-1)[mode])
            T+=best
    return T
if __name__=='__main__':
    r=int(sys.argv[1]); N=int(sys.argv[2])
    worst={0:99,1:99}; gap=[99,99]; bad=[0,0]; ex=[None,None]
    for x in itertools.product(range(1,N+1),repeat=r):
        x=list(x); A=sum(x[::2]);B=sum(x[1::2])
        if A<4 or B<4: continue
        f=F(A)+F(B); 
        for m in (0,1):
            L=bound(x,m)
            if m==0:
                b,_=brute(x); assert L<=b,(x,L,b)
            if L<f: bad[m]+=1; ex[m]=ex[m] or (x,L,f,b)
    print(r,N,'violations of L>=F for full/line counts',bad,ex)
