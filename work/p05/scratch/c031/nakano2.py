import sys;sys.argv=['x','120']
import numpy as np,warnings;warnings.filterwarnings('ignore')
import nakano;nakano.TR=120
rng=np.random.default_rng(5)
for p,q in [(1.01,2),(1.03,2),(1.06,2),(1.1,2),(1.15,2),(1.01,1.02),(1.01,1.1),(1.02,1.04),(1.95,2)]:
    o=[]
    for a,b in [(2,1),(1,2),(4,3)]:
        g,X=nakano.run(p,q,a,b,rng);o.append('%.2e'%g)
    print(p,q,o,flush=True)
