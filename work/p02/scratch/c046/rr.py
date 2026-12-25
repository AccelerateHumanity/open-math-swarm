import sys, sympy as sp
x=sp.symbols('x')
for fn in sys.argv[1:]:
    seen={}
    for line in open(fn):
        t=line.split(); g6=t[0]; c=list(map(int,t[1:]))
        key=tuple(c)
        if key in seen: 
            if seen[key]: print("REALROOTED",fn,g6,c)
            continue
        P=sp.Poly(list(reversed(c)),x)
        r=sp.Poly(P,x).count_roots()  # real roots with multiplicity
        seen[key]=(r==P.degree())
        if seen[key]: print("REALROOTED",fn,g6,c)
    print(fn,"distinct",len(seen))
