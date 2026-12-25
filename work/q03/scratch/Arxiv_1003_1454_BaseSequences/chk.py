def p(s): return [1 if c=='+' else -1 for c in s if c in '+−-']
def N(a,k): return sum(a[i]*a[i+k] for i in range(len(a)-k))
X=p("+ − − + + − − + + − − − − + − − + + − + +"+"+−−−++−+−−++−+−+−−+−+")
Y=p("+ + + + + + + − − − + + − + − − + + − + −"+"−−−−++−+−+−++−+−−−−+−")
Z=p("+ + + − + + + − − − − − + − + + + − − − +"+"− + + + − + + − − − + + + + + − + + ++")
W=p("+ − − − + + + + − − + + − − + − + − + − +"+"− − + + + + + + + + + + − + + − + − −+")
print(len(X),len(Y),len(Z),len(W))
print([N(X,k)+N(Y,k)+N(Z,k)+N(W,k) for k in range(1,42)])
