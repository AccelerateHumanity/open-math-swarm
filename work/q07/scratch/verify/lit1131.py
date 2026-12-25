import numpy as np
from numpy.polynomial import legendre as L, polynomial as P
from scipy.optimize import minimize
def I(x):
    n=len(x);V=L.legvander(np.array(x),n-1)*np.sqrt(np.arange(n)+.5)
    try:return (np.linalg.inv(V)**2).sum()
    except Exception:return 1e9
rng=np.random.default_rng(1)
for n in range(2,9):
    b=(9e9,None);ends=0
    for t in range(60):
        r=minimize(lambda th:I(np.cos(th)),np.sort(rng.uniform(0,np.pi,n)),method='BFGS')
        if r.fun<b[0]-1e-13:b=(r.fun,np.sort(np.cos(r.x)))
    print(n,b)
print(np.roots([165375,-519750,491040,-146912]),np.roots([8751645,-50407623,107959446,-102007584,35949952]))
