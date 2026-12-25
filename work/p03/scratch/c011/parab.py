# independent implementation (orbit of rho, left action): rank-2 domains, any codomain; injective + parabolic pairs
import sys,itertools
def cartan(t,n):
    C=[[2 if i==j else 0 for j in range(n)] for i in range(n)]
    def e(i,j,a=-1,b=-1):C[i][j]=a;C[j][i]=b
    if t in'ABF':
        for i in range(n-1):e(i,i+1)
        if t=='B':e(n-2,n-1,-2,-1)
        if t=='F':e(1,2,-2,-1)
    if t=='D':
        for i in range(n-2):e(i,i+1)
        e(n-3,n-1)
    if t=='E': # chain 1..n-1, node n attached to node 3 from the right end (n-3)
        for i in range(n-2):e(i,i+1)
        e(n-4,n-1)
    return C
def show(J):return ''.join(str(i+1) for i in range(12) if J>>i&1)
def go(t,n):
    C=cartan(t,n);full=(1<<n)-1;N=range(n);rho=(1,)*n;memo={}
    def refl(v,j):
        a=v[j];r=C[j];return tuple(v[i]-a*r[i] for i in N)
    def up(v,J):
        k=(v,J);r=memo.get(k)
        if r is None:
            r=v;go=True
            while go:
                go=False
                for j in N:
                    if J>>j&1 and r[j]>0:r=refl(r,j);go=True
            memo[k]=r
        return r
    red={}
    def w0(v,J): # group multiplication by longest element of J
        if J not in red:
            r=rho;L=[];go=True
            while go:
                go=False
                for j in N:
                    if J>>j&1 and r[j]>0:r=refl(r,j);L.append(j);go=True
            red[J]=L
        for j in red[J]:v=refl(v,j)
        return v
    top=up(rho,full)
    par={w0(top,J) for J in range(full+1)}
    out=[]
    for J in range(1,full+1):
        for K in range(1,full+1):
            if J|K!=full or J==K or J==full or K==full:continue
            v=rho;a=[v];k=0
            while v!=top:v=up(v,(J,K)[k%2]);k+=1;a.append(v)
            if k<3:continue
            v=rho;b=[v];l=0
            while v!=top:v=up(v,(K,J)[l%2]);l+=1;b.append(v)
            if l!=k:continue
            P=(a[-2] in par) and (b[-2] in par)
            if k in(3,4,6) : out.append((k,J,K,P))
    print(t,n,'pairs m=3,4,6:',[sum(o[0]==k for o in out) for k in(3,4,6)],'parabolic:',{k:[show(J)+' '+show(K) for q,J,K,P in out if P and q==k] for k in(3,4,6)},flush=True)
    return out
if __name__=='__main__':
    for a in sys.argv[1:]:go(a[0],int(a[1:]))
