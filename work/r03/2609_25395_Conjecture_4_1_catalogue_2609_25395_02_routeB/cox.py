import numpy as np, itertools, sys, random, math
from collections import defaultdict
def cartan(name):
    t,n=name[0],int(name[1:]); m=np.full((n,n),2);np.fill_diagonal(m,1)
    E=[(i,i+1,3) for i in range(n-1)]
    if t=='B':E[-1]=(n-2,n-1,4)
    if t=='H':E[-1]=(n-2,n-1,5)
    if t=='F':E[1]=(1,2,4)
    if t=='D':E=[(i,i+1,3) for i in range(n-2)]+[(n-3,n-1,3)]
    for i,j,k in E:m[i,j]=m[j,i]=k
    return -np.cos(np.pi/m)
class Cox:
    def __init__(s,name):
        B=s.B=cartan(name) if isinstance(name,str) else name; n=s.n=len(B); G=[]
        I=np.eye(n)
        roots=[I[i] for i in range(n)];key=lambda v:tuple(np.round(v,6)+0.0)
        idx={key(v):i for i,v in enumerate(roots)};q=0
        while q<len(roots):
            v=roots[q];q+=1
            for i in range(n):
                u=v.copy();u[i]-=2*B[i]@v
                if u.min()>-1e-9 and key(u) not in idx: idx[key(u)]=len(roots);roots.append(u)
        s.N=N=len(roots);s.R=R=np.array(roots)
        Gr=s.G=R@B@R.T
        allr=np.vstack([R,-R]); 
        ix={key(v):i for i,v in enumerate(allr)}
        s.t=[tuple(ix[key(allr[j]-2*(R[i]@B@allr[j])*R[i])] for j in range(2*N)) for i in range(N)]
        # dihedral closure: comb[i,j] = roots in open cone
        s.comb=[[None]*N for _ in range(N)]
        for i in range(N):
            for j in range(i+1,N):
                g=Gr[i,j];M=np.array([[1,g],[g,1]]);c=np.linalg.solve(M,np.vstack([Gr[i],Gr[j]]))
                res=c[0][:,None]*R[i]+c[1][:,None]*R[j]-R
                ok=(abs(res).max(1)<1e-7)&(c[0]>1e-7)&(c[1]>1e-7)
                l=sum(1<<int(k) for k in np.nonzero(ok)[0]);s.comb[i][j]=s.comb[j][i]=l
        # group elements
        e=tuple(range(2*N));el={e:0};L=[e];q=0
        while q<len(L) :
            w=L[q];q+=1
            for i in range(n):
                u=tuple(w[a] for a in s.t[i])   # w*s_i
                if u not in el: el[u]=len(L);L.append(u)
            if len(L)>200000: raise Exception
        s.el=L;s.id=el
        s.len=[sum(1 for a in w[:N] if a>=N) for w in L]
        tt=s.t
        s.rm=[[el[tuple(w[a] for a in tt[i])] for i in range(N)] for w in L]
        s.lm=[[el[tuple(tt[i][a] for a in w)] for i in range(n)] for w in L]
        s.tid=[el[x] for x in tt]
        s.up=[[(i,s.rm[w][i]) for i in range(N) if L[w][i]<N] for w in range(len(L))]
    def cl(s,A):
        # A bitmask
        ch=[i for i in range(s.N) if A>>i&1];q=0
        while q<len(ch):
            i=ch[q]
            for j in ch[:q]:
                new=s.comb[i][j]&~A
                while new:
                    b=new&-new;A|=b;ch.append(b.bit_length()-1);new^=b
            q+=1
        return A
    def reach(s,A,start=0):
        seen=bytearray(len(s.el));seen[start]=1;st=[start]
        while st:
            w=st.pop()
            for i,v in s.up[w]:
                if A>>i&1 and not seen[v]: seen[v]=1;st.append(v)
        return seen
    def conj(s,A,i):
        r=0
        for k in range(s.N):
            if A>>k&1: r|=1<<s.t[i][k]
        return r
    def closed(s,limit=10**9,seed=0):
        """all closed sets, or a random sample"""
        full=(1<<s.N)-1
        S={0};st=[0]
        while st and len(S)<limit:
            A=st.pop()
            for i in range(s.N):
                if not A>>i&1:
                    B=s.cl(A|1<<i)
                    if B not in S:S.add(B);st.append(B)
        return S
