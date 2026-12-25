import sys; sys.argv=['x','6','9','[1,1.2,1.9,2.1]','0.1']; src=open(__import__('os').path.dirname(__file__)+'/bnb.py').read().split('lo=np.zeros((1,d))')[0]; exec(src)
rng=np.random.default_rng(0); worst=9
for w in (.003,.02,.1,.3):
    c0=np.sort(rng.uniform(.05,3.09,(4000,d)),1); r=rng.uniform(0,w,(4000,d)); v,_=bound(c0-r,c0+r)
    for rep in range(20):
        sg=rng.choice([-1,1],(4000,d))*(1 if rep%2 else rng.uniform(0,1,(4000,d))); x=np.concatenate([np.zeros((4000,1)),c0+r*sg,np.full((4000,1),np.pi)],1)
        p=P(x)[0]; K=np.einsum('aim,ajm,m->aij',p,p,wt); e=np.linalg.eigvalsh(K); I=np.where(e[:,0]>1e-9,(1/np.maximum(e,1e-12)).sum(1),np.inf); worst=min(worst,(I-v).min())
    print(w,'min(I - bound)=',worst)
