# r_2 = <h,e>, [h,e]=e, acting on V = V0 + V1 over F_2 by H = diag(0, I), E = [[0,B],[C,0]].
# Look for v in V0 lying in the generalized null spaces of H, E, H+E with Cv != 0.
import numpy as np, itertools, random
def gnull(T,v,p=2):
    n=T.shape[0]; w=v.copy()
    for _ in range(n): w=(T@w)%p
    return not w.any()
random.seed(1)
for a in range(1,4):
  for b in range(1,4):
    n=a+b; found=0
    for B in itertools.product(range(2),repeat=a*b):
      B=np.array(B).reshape(a,b)
      for C in itertools.product(range(2),repeat=a*b):
        C=np.array(C).reshape(b,a)
        H=np.zeros((n,n),int); H[a:,a:]=np.eye(b,dtype=int)
        E=np.zeros((n,n),int); E[:a,a:]=B; E[a:,:a]=C
        assert not ((H@E-E@H-E)%2).any()
        for vv in itertools.product(range(2),repeat=a):
          if not any(vv): continue
          v=np.array(list(vv)+[0]*b)
          if not ((E@v)%2).any(): continue
          if gnull(E,v) and gnull((H+E)%2,v):
            found+=1
            if found<=2: print("a,b",a,b,"B",B.tolist(),"C",C.tolist(),"v",vv)
    print(a,b,"found",found)
