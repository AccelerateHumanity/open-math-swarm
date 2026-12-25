# optimise d(K,T)-n over unions of orbits of a finite group: python3 sym.py seed seconds ; 3-dim groups
import sys,time;from dt import *
def rz(t):c,s=np.cos(t),np.sin(t);return np.array([[c,-s,0],[s,c,0],[0,0,1.]])
inv=-np.eye(3);sh=np.diag([1,1,-1.]);rx=np.diag([1,-1,-1.]);mx=np.diag([1,-1,1.]);p3=np.array([[0,0,1],[1,0,0],[0,1,0.]])
def gen(gs):
    G=[np.eye(3)];i=0
    while i<len(G):
        for g in gs:
            h=G[i]@g
            if not any(np.abs(h-x).max()<1e-8 for x in G):G.append(h)
        i+=1
    return G
GR={}
for m in(2,3,4,5,6,7):
    a=rz(2*np.pi/m);GR[f'C{m}']=gen([a]);GR[f'C{m}v']=gen([a,mx]);GR[f'D{m}']=gen([a,rx])
    if m!=3 or 1:GR[f'S{2*m}']=gen([rz(np.pi/m)@sh]);GR[f'D{m}d']=gen([rz(np.pi/m)@sh,mx]);GR[f'D{m}h']=gen([a,mx,sh])
GR['T']=gen([p3,np.diag([-1,-1,1.])]);GR['Td']=gen([p3,np.diag([-1,-1,1.]),np.array([[0,1,0],[1,0,0],[0,0,1.]])]);GR['Cs']=gen([mx])
GR={k:np.array(g) for k,g in GR.items() if not any(np.abs(x-inv).max()<1e-8 for x in g)}
if __name__=='__main__':
    seed,T=int(sys.argv[1]),float(sys.argv[2]);rng=np.random.default_rng(seed);t0=time.time();top={}
    def body(nm,x):
        P=(GR[nm]@x.T).transpose(0,2,1).reshape(-1,3);return P
    def f(nm,x,s=24):
        try:return d(body(nm,x),s,seed=int(rng.integers(1<<30)))
        except Exception:return 0
    names=list(GR)
    while time.time()-t0<T:
        nm=names[rng.integers(len(names))];k=int(rng.integers(1,max(2,min(5,14//len(GR[nm])+2))))
        def rnd():
            x=rng.normal(size=(k,3));x/=np.linalg.norm(x,axis=1)[:,None]
            for r in x:
                u=rng.random()
                if u<.25:r[1]=0
                elif u<.4:r[:2]=0
                elif u<.5:r[2]=0
            return x
        b,x=max(((f(nm,x),x) for x in (rnd() for _ in range(15))),key=lambda z:z[0]);s=.2;fail=0
        while s>1e-3 and time.time()-t0<T:
            u=x+s*rng.normal(size=x.shape)*(x!=0)*(rng.random(x.shape)<.6);v=f(nm,u)
            if v>b and (v:=min(v,f(nm,u,50)))>b:b,x=v,u;s*=1.3;fail=0
            else:
                fail+=1
                if fail%6==0:s*=.7
            if s<.05 and b<2.97:break
        if b>top.get(nm,3.0005):
            b=f(nm,x,400)
            if b>top.get(nm,3.0005):top[nm]=b;print(nm,k,round(b,6),np.round(x,5).tolist(),flush=True)
