import numpy as np
rng=np.random.default_rng(1);n=1000000
def orth(sc):
    a=rng.normal(size=(n,6))*sc;b=rng.normal(size=(n,6))*(sc[:, rng.permutation(6)] )
    a/=np.linalg.norm(a,axis=1)[:,None];b-=(a*b).sum(1)[:,None]*a;b/=np.linalg.norm(b,axis=1)[:,None];return a,b
Bs={'0':lambda f,t:0*f,'.5':lambda f,t:0*f+.5,'1':lambda f,t:0*f+1,'.5/w':lambda f,t:.5/(1-t),'.5+.5/w':lambda f,t:.5+.5/(1-t),'1/w':lambda f,t:1/(1-t),'.5(1+h)':lambda f,t:.5+.5*f/(1-t),'2':lambda f,t:0*f+2}
fs={'f2/2w':lambda f,t:f*f/(1-t)/2,'f(f+t)/2':lambda f,t:f*(f+t)/2,'f/2':lambda f,t:f/2,'f':lambda f,t:f,'fp':lambda f,t:f*(f+t),'0':lambda f,t:0*f,'f/(2-t)':lambda f,t:f/(2-t)}
S=[]
for rd in range(3):
    sc=np.exp(rng.normal(size=(n,6))*rng.choice([0,1,2.5],size=(n,1)));a,b=orth(sc)
    g=lambda u,v,s:(u[:,s]*v[:,s]).sum(1)
    S0=slice(0,2);S1=slice(2,4);S.append([g(a,a,S1),g(b,b,S1),g(a,b,S1),g(a,a,S0),g(b,b,S0),g(a,b,S0)])
fi,fj,fq,ti,tj,tq=np.concatenate(S,axis=1);P=fq+tq;pi=fi+ti;pj=fj+tj
F0=np.maximum(pi+pj-2*P-1-(ti+tj)/2,0);mi=np.minimum(pj-P,1-pi+P);mj=np.minimum(pi-P,1-pj+P)
for nm,B in Bs.items():
    Bi,Bj=B(fi,ti),B(fj,tj);C=lambda f,t,b:(.5+f*(b-.5))/(1-t)
    G=.5*(fi*pj+fj*pi)-(fi+fj)*P+fq**2+(Bi+Bj)*fq*tq+(C(fi,ti,Bi)+C(fj,tj,Bj))*tq**2
    # y feasible interval (F0+y*m-G<=0)
    def sh(v):
        j=v.argmax();return round(float(v[j]),4),[round(float(z[j]),3) for z in (fi,fj,fq,ti,tj,tq)]
    best=np.full(len(fi),9.)
    for y in np.linspace(-1,1,81): best=np.minimum(best,F0+np.where(y>=0,y*mi,-y*mj)-G)
    print('B',nm,'best y',sh(best))
    for k,x in fs.items():
        y=x(fi,ti)-x(fj,tj);print('    ',k,sh(F0+np.where(y>=0,y*mi,-y*mj)-G))
