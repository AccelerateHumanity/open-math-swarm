import numpy as np, sys
from spectra import words
from comp import lap
def rule(w):
    """diagonal entry and list of off-diagonal targets of Delta (hand-derived)"""
    dg=0; mv=[]
    for c,a in w: dg+=(c-1)*(1+a)
    for i in range(len(w)-1):
        (P,p),(Q,q)=w[i],w[i+1]
        if not(p and q): dg+=1
        def put(x,y): mv.append(w[:i]+(x,y)+w[i+2:])
        if p and q:
            for j in range(1,P+Q):
                if j!=P: put((j,1),(P+Q-j,1))
        elif p==0 and q:
            for j in range(1,P+1): put((j,1),(P+Q-j,0))
        elif p and q==0:
            for j in range(1,Q+1): put((P+Q-j,0),(j,1))
    return dg,mv
def info(w):
    t=0;L=[];R=[];I=[];ones=[];mid=[]
    iv=[]
    for c,a in w: iv.append((t,t+c,a)); t+=c
    ones=[(x,y) for x,y,a in iv if a==0]
    return iv,ones
def cands(n):
    th=np.pi/(n+2); h=lambda p: np.sin(th*p)
    H=lambda u,v: sum(h(p) for p in range(u+1,v+1))
    def split(w):
        iv,ones=info(w); u=ones[0][0]; v=ones[-1][1]
        out=0;inn1=0;innX=0
        for x,y,a in iv:
            for e in range(x+1,y):
                if y<=u: out+=h(e)
                elif x>=v: out+=h(e+1)
                elif a==0: inn1+=h(e)+h(e+1)
                else: innX+=h(e)+h(e+1)
        return u,v,out,inn1,innX
    def A(w): u,v,o,i,x=split(w); return o+i
    def B(w): u,v,o,i,x=split(w); return H(u,v)
    def C(w): u,v,o,i,x=split(w); return H(u,v)+o
    def D(w): u,v,o,i,x=split(w); return H(u,v)+o+i+x
    def E(w): u,v,o,i,x=split(w); return H(u,v)+o+i
    def F(w): u,v,o,i,x=split(w); return H(u,v)+o+(i+x)/2
    def G_(w): u,v,o,i,x=split(w); return H(u,v)+2*o+i+x
    return dict(A=A,B=B,C=C,D=D,E=E,F=F,G=G_)
if __name__=="__main__":
    for n in range(2,7):          # check the hand-derived rule against the matrix
        for m in range(n+2):
            for k in range(n+1):
                W=words(n+1,n+1-k,m)
                if not W: continue
                L=lap(n,m,k); ix={w:i for i,w in enumerate(W)}; R=np.zeros_like(L)
                for w in W:
                    dg,mv=rule(w); R[ix[w],ix[w]]+=dg
                    for v in mv: R[ix[v],ix[w]]+=1
                assert np.abs(R-abs(L)).max()<1e-9,(n,m,k)
    print("rule ok")
    for n in range(2,int(sys.argv[1])+1):
        lam=2-2*np.cos(np.pi/(n+2)); C=cands(n)
        for r in range(2,n+2):
            for k in range(0,r):
                W=words(n+1,n+1-k,n+1-r)
                if not W: continue
                s=r-k; o=[]
                for nm,f in C.items():
                    val={w:f(w) for w in W}
                    slack=min(rule(w)[0]*val[w]-sum(val[v] for v in rule(w)[1])-lam*val[w] for w in W)
                    o.append(f"{nm}:{'OK' if slack>-1e-9 and min(val.values())>1e-9 else round(slack,3)}")
                print("n",n,"r",r,"k",k,"s",s,*o)
