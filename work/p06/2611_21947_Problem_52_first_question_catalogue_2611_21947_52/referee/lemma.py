# Own adversarial test of step 5 at the extreme admissible entries (sign patterns), no row-sum use.
import numpy as np
r=np.random.default_rng(7);w=9
for _ in range(20000):
    k=int(r.integers(1,40));c=r.uniform(.001,.5);t=c/4/k
    M=r.choice([-t,t],(k,k)) if r.random()<.7 else np.full((k,k),r.choice([-t,t]))
    np.fill_diagonal(M,r.choice([c/2,1.],k) if r.random()<.5 else c/2)
    V=np.linalg.inv(M)
    w=min(w,(1/(2*k)+c/8*V).min()*k,.5-c/8*V.sum(0).max())
print("min normalised slack",w)
