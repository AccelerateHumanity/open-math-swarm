"""For a symmetric generalized Cartan matrix B (2 on the diagonal, integers <=0 off it) and a positive real root b,
decide by SAT whether a 2-closed set A of positive roots, b not in A, has an increasing path e -> s_b with labels in A.
UNSAT proves there is none.  SAT gives a candidate, closed inside the label pool only (to be checked separately)."""
import sys, itertools, random, time
from pysat.solvers import Cadical153
def setup(B):
    n=len(B)
    ip=lambda x,y: sum(x[i]*B[i][j]*y[j] for i in range(n) for j in range(n) if x[i] and y[j])
    return n,ip
def interval(B,b,maxn):
    n,ip=setup(B); I=tuple(tuple(int(i==j) for j in range(n)) for i in range(n))
    # w stored as tuple of images of simple roots; w*s_a : x -> w(x)-(x,a) w(a)
    app=lambda w,x: tuple(sum(x[j]*w[j][i] for j in range(n)) for i in range(n))
    Ba=lambda a: [sum(a[j]*B[j][i] for j in range(n)) for i in range(n)]
    def mul(w,a):
        wa=app(w,a); c=Ba(a)
        return tuple(tuple(w[i][k]-c[i]*wa[k] for k in range(n)) for i in range(n))
    def inv(w):  # positive roots x with w x<0
        word=[]; v=w
        while True:
            for i in range(n):
                if min(v[i])<0: break
            else: break
            word.append(i); v=mul(v,I[i])
        # w = s_{ik}..., w=v' s_{word[-1]}.. s_{word[0]}
        out=[]
        for k in range(len(word)):
            x=I[word[k]]
            for j in reversed(range(k)):
                c=sum(x[m]*B[m][word[j]] for m in range(n)); y=list(x); y[word[j]]-=c; x=tuple(y)
            out.append(x)
        return out
    t=mul(I,b); seen={t:None}; st=[t]
    while st:
        w=st.pop(); L=[]
        for a in inv(w):
            u=mul(w,a); L.append((a,u))
            if u not in seen:
                seen[u]=None; st.append(u)
                if len(seen)>maxn: return None
        seen[w]=L
    return I,t,seen
def cone_member(a,b,c):
    # c = p a + q b with p,q>=0 (a,b independent)?
    n=len(a)
    for i in range(n):
        for j in range(i+1,n):
            d=a[i]*b[j]-a[j]*b[i]
            if d:
                p=c[i]*b[j]-c[j]*b[i]; q=a[i]*c[j]-a[j]*c[i]
                if d<0: p,q,d=-p,-q,-d
                return p>=0 and q>=0 and all(p*a[k]+q*b[k]==d*c[k] for k in range(n))
def solve(B,b,maxn=6000,extra=()):
    r=interval(B,b,maxn)
    if r is None: return None
    I,t,S=r
    labels=sorted({a for L in S.values() for a,_ in L}|set(extra))
    if len(labels)>260: return None
    v={}; 
    for a in labels: v[a]=len(v)+1
    s=Cadical153(); s.add_clause([-v[b]])
    n,ip=setup(B)
    planes={}
    for x,y in itertools.combinations(labels,2):
        for z in labels:
            if z!=x and z!=y and cone_member(x,y,z): s.add_clause([-v[x],-v[y],v[z]])
    k=len(v); node={}
    for w in S: k+=1; node[w]=k
    s.add_clause([node[t]])
    for w,L in S.items():
        if w==I: continue
        cl=[-node[w]]
        for a,u in L:
            k+=1; s.add_clause([-k,v[a]]); s.add_clause([-k,node[u]]); cl.append(k)
        s.add_clause(cl)
    if not s.solve(): return (len(S),len(labels),None)
    m=set(x for x in s.get_model() if x>0)
    A={a for a in labels if v[a] in m}
    # path
    path=[];w=t
    while w!=I:
        for a,u in S[w]:
            if a in A and node[u] in m: path.append(a);w=u;break
    return (len(S),len(labels),(sorted(A),path[::-1]))
def roots(B,maxh):
    n,ip=setup(B); I=[tuple(int(i==j) for j in range(n)) for i in range(n)]
    R=set(I); st=list(I)
    while st:
        x=st.pop()
        for i in range(n):
            y=list(x); y[i]-=ip(x,I[i]); y=tuple(y)
            if min(y)>=0 and sum(y)<=maxh and y not in R: R.add(y); st.append(y)
    return sorted(R,key=lambda x:(sum(x),x))
def gcm(n,edges):
    B=[[2*(i==j) for j in range(n)] for i in range(n)]
    for e in edges:
        i,j=e[:2]; B[i][j]=B[j][i]=-(e[2] if len(e)>2 else 1)
    return B
if __name__=="__main__":
    fam={'A2~':gcm(3,[(0,1),(1,2),(2,0)]),'A3~':gcm(4,[(0,1),(1,2),(2,3),(3,0)]),
     'D4':gcm(4,[(0,1),(0,2),(0,3)]),'univ3':gcm(3,[(0,1,2),(1,2,2),(0,2,2)]),
     'tri+pend':gcm(4,[(0,1),(1,2),(2,0),(0,3)]),'path inf':gcm(3,[(0,1,2),(1,2,1)]),
     'path inf inf':gcm(3,[(0,1,2),(1,2,2)]),'t112':gcm(3,[(0,1),(1,2),(0,2,2)]),'t122':gcm(3,[(0,1),(1,2,2),(0,2,2)]),
     'K4':gcm(4,[(i,j) for i in range(4) for j in range(i)]),
     'A4~':gcm(5,[(i,(i+1)%5) for i in range(5)]),'D4~':gcm(5,[(0,i) for i in range(1,5)]),
     'path4i':gcm(4,[(0,1,2),(1,2),(2,3)]),'path4mi':gcm(4,[(0,1),(1,2,2),(2,3)]),'star inf':gcm(4,[(0,1,2),(0,2),(0,3)]),
     'C4+diag':gcm(4,[(0,1),(1,2),(2,3),(3,0),(0,2)])}
    names=sys.argv[3:] or fam
    for nm in names:
        B=fam[nm]; t0=time.time(); c=0; big=0; mx=0
        for b in roots(B,int(sys.argv[1])):
            if time.time()-t0>float(sys.argv[2]): break
            r=solve(B,b)
            if r is None: big+=1; continue
            c+=1; mx=max(mx,r[0])
            if r[2]: print("SAT",nm,B,"b=",b,"A=",r[2][0],"path=",r[2][1],flush=True); break
        print(nm,"checked",c,"too big",big,"max interval",mx,"time %.0f"%(time.time()-t0),flush=True)
