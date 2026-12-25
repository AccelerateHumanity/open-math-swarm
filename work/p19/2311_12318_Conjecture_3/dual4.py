from scipy.optimize import linprog
import sys
S,T=int(sys.argv[1]),int(sys.argv[2])
def mu(a,b): return (2.0**-(a+1) if a<S else 2.0**-S)*(2*3.0**-(b+1) if b<T else 3.0**-T)
ix={(a,b):a*(T+1)+b for a in range(S+1) for b in range(T+1)}
A=[]
for (a,b) in ix:
  r=[0]*len(ix)
  for c in {(a,b),(min(a+1,S),b),(a,min(b+1,T))}: r[ix[c]]=-1
  A.append(r)
s=linprog([mu(*k) for k in ix],A_ub=A,b_ub=[-1]*len(A),bounds=(0,None),method='highs-ds')
D=2**S*3**T
print(s.fun, s.fun*D, 'h then W*N')
for a in range(S+1): print([round(s.x[ix[a,b]],3) for b in range(T+1)],'   ',[round(-s.ineqlin.marginals[ix[a,b]]*D,3) for b in range(T+1)])
