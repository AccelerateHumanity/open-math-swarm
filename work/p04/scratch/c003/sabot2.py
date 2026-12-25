# near rank one: a1 = x*d, 1/a2 = d ; gap at first order in 1/eps, normalised
from sabot import *
def gap(p,g1,g2,m,r):   # m = multiplicity of a2, a1 simple (complete graph K_{m+1})
    n=m+1; g=(g1+m*g2)/n; h=(g1-g2)/n; e=np.sqrt(2)*abs(g.imag)
    return ((A(p,g,g)-S(p,g,g,r))+m*(A(p,g,h)-S(p,g,h,r)))*e
for p in(.1,.25,.5):
  for m in(1,2,4,9,30):
    for d in(.05,.1,.3):
      v=[]
      for x in np.linspace(-6,6,49):
        g1=1/(x*d+1j*s); g2=1/(1/d+1j*s)
        v.append((gap(p,g1,g2,m,rs[p])/d**2,x))
      print(p,m+1,d,min(v),flush=True)
