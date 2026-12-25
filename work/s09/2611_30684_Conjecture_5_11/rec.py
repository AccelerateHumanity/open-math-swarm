import sys; sys.argv=['x','5','3']
exec(open('full.py').read().split("if __name__")[0])
p=table(11)
def sh(f,k=2): return F(f.n.compose(A,C*q**k,q),f.d.compose(A,C*q**k,q))
def eq(f,g): return f.n*g.d==g.n*f.d
def g(k): return F(sum((q**i for i in range(k+1)),one*0)*(1+A*q**k)*(1+C),1-A*C*q**(2*k+1))
for n in range(2,8):
  print(n,all(eq(p[n].get(k,Z), (sh(p[n-1][k-1]) if k-1 in p[n-1] else Z)+(g(n-2)*(sh(p[n-2][k]) if k in p[n-2] else Z)).neg()) for k in range(n+1)))
import itertools
def fac(d): 
  return sorted((e,m) for x,m in d.factor()[1] for e in [max(k[2] for k in x.to_dict())] for _ in [0])
for par in (0,1):
 for a in (2,3):
  for S in itertools.combinations(range(6),a):
    t=Z
    for pi in itertools.permutations(range(a)):
      sg=(-1)**sum(pi[i]>pi[j] for i in range(a) for j in range(i+1,a)); x=I
      for i in range(a): x=x*p[2*S[i]+par].get(2*pi[i]+par,Z) if 2*S[i]+par<len(p) else Z
      t=t+(x if sg>0 else x.neg())
    if t.n: n,d=norm(t); print(par,S,'DEN exps',fac(d),'NUM nfac',[(len(x),m) for x,m in n.factor()[1]])
