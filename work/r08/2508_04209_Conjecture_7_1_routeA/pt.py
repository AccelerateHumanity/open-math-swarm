import numpy as np
rng=np.random.default_rng(1);n=2000000
# random 2x2 PSD Phi,Theta with Phi+Theta<=I : realise via random vectors in R^6: orthonormal-ish pair (e_i,e_j) split in 3 orth subspaces
def orth(sc):
    a=rng.normal(size=(n,6))*sc;b=rng.normal(size=(n,6))*(sc[:, rng.permutation(6)] )
    a/=np.linalg.norm(a,axis=1)[:,None];b-=(a*b).sum(1)[:,None]*a;b/=np.linalg.norm(b,axis=1)[:,None];return a,b
fs={'f2/2w':lambda f,t:f*f/(1-t)/2,'f(f+t)/2':lambda f,t:f*(f+t)/2,'f2/2':lambda f,t:f*f/2,'f/2':lambda f,t:f/2,'f':lambda f,t:f,'0':lambda f,t:0*f,'f/(2-t)':lambda f,t:f/(2-t)}
for rd in range(4):
    sc=np.exp(rng.normal(size=(n,6))*rng.choice([0,1,2.5],size=(n,1)));a,b=orth(sc)
    g=lambda u,v,s:(u[:,s]*v[:,s]).sum(1)
    S0=slice(0,2);S1=slice(2,4)
    ti,tj,tq=g(a,a,S0),g(b,b,S0),g(a,b,S0);fi,fj,fq=g(a,a,S1),g(b,b,S1),g(a,b,S1)
    a0,b0,a1,b1=ti-tq,tj-tq,fi-fq,fj-fq
    G=.5*(a1*(b0+b1)+(a0+a1)*b1)+.5*tq*((tq+fq-fi)/(1-ti)+(tq+fq-fj)/(1-tj))
    # signed y=x_i-x_j: y>=0 min(be,1-al); y<0: |y|min(al,1-be)
    F0=np.maximum(a0+a1+b0+b1-1-(ti+tj)/2,0)
    mi=np.minimum(b0+b1,1-a0-a1);mj=np.minimum(a0+a1,1-b0-b1)
    print('y=0 worst',(F0-G).max())
    # feasible interval nonempty for signed y: grid
    ys=np.linspace(-1,1,81);best=np.full(n,9.)
    for y in ys: best=np.minimum(best,F0+np.where(y>=0,y*mi,-y*mj)-G)
    j=best.argmax();print('best y worst',best[j],[round(float(z[j]),4) for z in (fi,fj,fq,ti,tj,tq)])
    for nm,x in fs.items():
        y=x(fi,ti)-x(fj,tj);v=F0+np.where(y>=0,y*mi,-y*mj)-G;j=v.argmax();print(nm,v[j],[round(float(z[j]),4) for z in (fi,fj,fq,ti,tj,tq)])
