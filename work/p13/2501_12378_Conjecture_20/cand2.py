import numpy as np, sys
from spectra import words
from cand import rule
def cands(n):
    N=n+1; th=np.pi/(n+2); h=lambda p: np.sin(th*p)
    H=lambda u,v: sum(h(p) for p in range(u+1,v+1))
    def parts(w):
        iv=[];t=0
        for c,a in w: iv.append((t,t+c,a)); t+=c
        s=sum(1 for x in iv if x[2]==0); return iv,s
    def phi0(w): return np.prod([c for c,a in w if a==0])
    def D(mid,one):
        def f(w):
            iv,s=parts(w); i=0; tot=0
            for x,y,a in iv:
                if a==0:
                    i+=1
                    if one=='mean': tot+=(y-x-1)*H(x,y)/(y-x)
                    else: tot+=sum(h(e)+h(e+1) for e in range(x+1,y))/2
                else:
                    for e in range(x+1,y):
                        if i==0: tot+=h(e)
                        elif i==s: tot+=h(e+1)
                        else: tot+=mid(h(e),h(e+1))
            return tot*phi0(w)
        return f
    def span(w):
        iv,s=parts(w); o=[x for x in iv if x[2]==0]
        return H(o[0][0],o[-1][1])
    d=dict(Dmean=D(lambda a,b:(a+b)/2,'mean'),Dtrap=D(lambda a,b:(a+b)/2,'trap'),Dmax=D(max,'mean'),Dsum=D(lambda a,b:a+b,'mean'),S=lambda w:span(w)*phi0(w))
    dm=d['Dmean']; d['S+D']=lambda w:span(w)*phi0(w)+dm(w)
    return d
if __name__=="__main__":
    for n in range(2,int(sys.argv[1])+1):
        lam=2-2*np.cos(np.pi/(n+2)); C=cands(n)
        for r in range(2,n+2):
            for k in range(0,r):
                W=words(n+1,n+1-k,n+1-r)
                if not W: continue
                R={w:rule(w) for w in W}; o=[]
                for nm,f in C.items():
                    val={w:f(w) for w in W}
                    if min(val.values())<1e-9: o.append(nm+":nonpos"); continue
                    q,w0=min(((R[w][0]*val[w]-sum(val[v] for v in R[w][1]))/val[w],w) for w in W)
                    o.append(f"{nm}:{'OK' if q>=lam-1e-9 else 'no'}{q/lam:.2f}" + ("" if q>=lam-1e-9 or n<int(sys.argv[1]) else " ".join("1X"[a]+str(c) for c,a in w0)))
                print("n",n,"r",r,"k",k,"s",r-k,*o)
