"""Independent test of the coefficient rigidity (Prop. 2.2/Lemma 2.8) of arXiv:2609.23343.
Built directly from: (X-Y)F_Ac(2Y-X) mod F_B(X) = sum G_i(Y) X^i and F_H | G_i (0<=i<b).
None of the paper's closed formulas is used. For every prime p<=PMAX and all b>=3, 3<=m<=p-2b-1
the tree of coefficient states (c_s,h_s,u_s), s<=L=6 (or b if larger), is enumerated over F_p.
Survivors expected: the AP state (t=1) and, for p=13,b=m=4, X^4+vX. Zero u-state = B not a set."""
import sys
def states(p,b,m,L):
    n=m+b-2
    C=[[0]*(n+2) for _ in range(n+2)]
    for i in range(n+2):
        C[i][0]=1
        for j in range(1,i+1): C[i][j]=(C[i-1][j-1]+C[i-1][j])%p
    def inner(e,k): # [X^k](2Y-X)^e
        return C[e][k]*pow(2,e-k,p)*(-1)**k%p if 0<=k<=e else 0
    co=[[ (inner(n-s,k-1)-inner(n-s,k))%p if n-s>=0 else 0 for k in range(b+L+1)] for s in range(L+1)]
    pw=[pow(-2,s,p) for s in range(L+1)]
    def resid(st,w):
        c=[x[0] for x in st];h=[x[1] for x in st];u=[x[2] for x in st]
        # rho[e][i]: X^(b+e) mod F_B, only needed for weight<=w
        def rem(k):
            v=[0]*b
            if k<b: v[k]=1; return v
            v=[0]*b; v[b-1]=1
            for _ in range(k-b+1):
                top=v[-1]; v=[0]+v[:-1]
                for q in range(1,min(b,w)+1): v[b-q]=(v[b-q]-top*u[q])%p
            return v
        R=[rem(k) for k in range(b+w+1)]
        out=[]
        for r in range(1,min(w,b)+1):
            i=b-r
            g=[sum(pw[s]*c[s]*co[s][i+e-s]*R[i+e-s][i] for s in range(e+1))%p for e in range(w+1)]
            # polynomial of degree d=m+r-1, coefficients g[0..]; divide by F_H, quotient degree r-1
            if w>m+r-1:
                assert g[w]==0
                continue
            q=[]
            for e in range(min(w,r-1)+1):
                q.append((g[e]-sum(q[s]*(h[e-s] if e-s<=m else 0) for s in range(e)))%p)
            if w>=r: out.append((g[w]-sum(q[s]*h[w-s] for s in range(r) if 0<=w-s<=m))%p)
        return out
    def extend(st,w):
        var=[a for a in range(3) if not((a==0 and w>n)or(a==1 and w>m)or(a==2 and (w>b or w==1)))]
        z=resid(st+[(0,0,0)],w)
        cols=[]
        for a in var:
            e=[0,0,0];e[a]=1
            cols.append([(x-y)%p for x,y in zip(resid(st+[tuple(e)],w),z)])
        rows=[[cols[a][i] for a in range(len(var))]+[-z[i]%p] for i in range(len(z))]
        piv=[];r=0;V=len(var)
        for a in range(V):
            k=next((i for i in range(r,len(rows)) if rows[i][a]),None)
            if k is None: continue
            rows[r],rows[k]=rows[k],rows[r]
            iv=pow(rows[r][a],-1,p);rows[r]=[x*iv%p for x in rows[r]]
            for i in range(len(rows)):
                if i!=r and rows[i][a]:
                    f=rows[i][a];rows[i]=[(x-f*y)%p for x,y in zip(rows[i],rows[r])]
            piv.append(a);r+=1
        if any(x[V] for x in rows[r:]): return []
        free=[a for a in range(V) if a not in piv]
        assert len(free)<=1,(p,b,m,w)
        res=[]
        for f in (range(p) if free else [0]):
            val=[0]*V
            if free: val[free[0]]=f
            for i,a in enumerate(piv): val[a]=(rows[i][V]-(rows[i][free[0]]*f if free else 0))%p
            x=[0,0,0]
            for a,vv in zip(var,val): x[a]=vv
            res.append(tuple(x))
        if w>=4 : assert not free,(p,b,m,w,'rank')
        return res
    layer=[[(1,1,1),x] for x in extend([(1,1,1)],1) if x[0] in (0,1)]
    for w in range(2,L+1):
        new=[]
        for st in layer:
            for x in extend(st,w):
                if w==2 and st[1][0]==0:   # dilation: x2 -> k^2 x2 ; keep class representatives
                    y=next((a for a in x if a),0)
                    if y and y not in reps: continue
                new.append(st+[x])
        layer=new
    return layer
if __name__=="__main__":
    lo,hi=int(sys.argv[1]),int(sys.argv[2])
    for p in [q for q in range(lo,hi+1) if q>10 and all(q%d for d in range(2,q))]:
        sq={x*x%p for x in range(1,p)}
        reps={1,next(x for x in range(2,p) if x not in sq)}
        cells=0
        for b in range(3,p):
            for m in range(3,p-2*b):
                cells+=1
                L=max(6,b)
                S=states(p,b,m,L)
                i2=pow(2,-1,p)
                ap=0
                for st in S:
                    us=[x[2] for x in st[1:b+1]]
                    if st[1][0]==1:
                        d=-4*pow((m+b-2)*(m+2*b-2),-1,p)%p
                        F=[1]
                        for k in range(b):
                            r=(k-(b-1)*i2)*d%p
                            F=[(x-r*y)%p for x,y in zip(F+[0],[0]+F)]
                        if F[1:]==us: ap+=1
                        else: print("NON-AP survivor t=1",p,b,m,st)
                    elif any(us): print("NON-AP survivor t=0",p,b,m,us)
                assert ap==1,(p,b,m,ap)
        print("p",p,"cells",cells,"checked",flush=True)
