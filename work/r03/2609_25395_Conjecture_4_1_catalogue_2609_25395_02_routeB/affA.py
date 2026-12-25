# affine S_n : w = window tuple (w(1..n)); right mult by (i j) swaps positions; increasing iff w(i)<w(j)
import sys,itertools
def run(n,allowed,L):
    """allowed(i,j): i in 0..n-1, j>i any int, j!=i mod n. BFS all reachable of length<=L. returns parent dict"""
    def val(w,j): return w[j%n]+(j//n)*n
    def length(w):
        s=0
        for i in range(n):
            for j in range(i+1,n): s+=abs((w[j]-w[i])//n)
        return s
    labs=[(i,j) for i in range(n) for j in range(i+1,i+n*(L+2)) if (j-i)%n and allowed(i,j)]
    e=tuple(range(n)); par={e:None}; fr=[e]
    while fr:
        nx=[]
        for w in fr:
            for i,j in labs:
                a=w[i];b=val(w,j)
                if a<b:
                    q,r=divmod(j,n); u=list(w);u[i]=b;u[r]=a-q*n;u=tuple(u)
                    if u not in par and length(u)<=L: par[u]=(w,(i,j)); nx.append(u)
        fr=nx
    return par
def refl(n,i,j):
    q,r=divmod(j,n);w=list(range(n));w[i]=j;w[r]=i-q*n;return tuple(w)
def path(par,t):
    p=[]
    while par[t]: t,l=par[t];p.append(l)
    return p[::-1]
if __name__=="__main__":
    # A = {a1, a3+N d, -a3+N>0 d, and all of {1,2}->{3,4}} : classes 0,1 | 2,3
    n=4
    def al(i,j):
        r=j%n
        if i<2 and r<2: return (i,j)==(0,1)
        return i>=2 and r>=2 or i<2 and r>=2
    par=run(n,al,int(sys.argv[1])); print(len(par))
    for i in range(n):
        for j in range(i+1,i+30):
            if (j-i)%n and refl(n,i,j) in par and not al(i,j): print("REACHED outside A",i,j,path(par,refl(n,i,j)))
