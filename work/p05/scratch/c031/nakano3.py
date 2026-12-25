import sys;sys.argv=['x','1500']
import numpy as np,warnings;warnings.filterwarnings('ignore')
import nakano;nakano.TR=1500
rng=np.random.default_rng(77)
for p,q,a,b in [(1.2,2,2,1),(1.15,2,2,1),(1.2,2,3,3),(1.5,1.6,2,1),(1.5,1.6,3,3),(1.8,2,3,3),(1.1,1.2,2,1),(1.1,1.2,3,3)]:
    g,X=nakano.run(p,q,a,b,rng);print(p,q,a,b,'%.2e'%g,flush=True)
