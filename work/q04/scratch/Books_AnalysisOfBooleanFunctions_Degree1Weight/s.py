import numpy as np, itertools
rng=np.random.default_rng(1); best=9
for n in range(1,11):
  X=np.array(list(itertools.product([1,-1],repeat=n)),float)
  for t in range(20000):
    a=rng.standard_normal(n)*rng.exponential(1,n)**rng.integers(0,4); a0=rng.standard_normal()*rng.random()*np.abs(a).sum()
    f=np.where(a0+X@a>=0,1.,-1.)
    w=f.mean()**2+((X.T@f/len(f))**2).sum()
    if w<best: best=w; print(n,w,a0,a)
print(best,2/np.pi)
