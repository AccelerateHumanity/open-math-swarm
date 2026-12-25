"""Check the countermodel. Worlds: u v v1 v2 | y ya yb | X (exploding, isolated)."""
from itertools import product
W=['u','v','v1','v2','y','ya','yb','X']
le={(w,w) for w in W}|{('u','v'),('u','v1'),('u','v2'),('v','v1'),('v','v2'),('y','ya'),('y','yb')}
R={('u','y'),('v','ya'),('v','yb'),('v1','yb'),('v2','ya'),('X','X')}
up={w:[z for z in W if (w,z) in le] for w in W}; su={w:[z for z in W if (w,z) in R] for w in W}
assert all((a,d) in le for a,b in le for c,d in le if b==c)
assert all(x=='X' for x,y in R if y=='X')                                   # N-suff
def Isuff(x,z): return any(z in su[a] and all(any((z,t) in le for t in su[s]) for s in up[a]) for a in up[x])
assert all(Isuff(x,z) for x,y in R for z in up[y])                          # I-suff (paper, Def V.1)
S=frozenset
def Imp(a,b): return S(w for w in W if all(z not in a or z in b for z in up[w]))
def Box(a): return S(w for w in W if all(z in a for y in up[w] for z in su[y]))
def Dia(a): return S(w for w in W if all(any(z in a for z in su[y]) for y in up[w]))
bot=S(['X']); top=S(W); neg=lambda a:Imp(a,bot)
ups=[S(c) for c in ({w for w,b in zip(W,bs) if b} for bs in product([0,1],repeat=8)) if 'X' in c and all(z in c for w in c for z in up[w])]
assert Imp(Dia(bot),bot)==top
for a,b in product(ups,ups):                                                 # axioms, all valuations
    assert Imp(Imp(Dia(a),Box(b)),Box(Imp(a,b)))==top
    assert Imp(Box(Imp(a,b)),Imp(Box(a),Box(b)))==top and Imp(Box(Imp(a,b)),Imp(Dia(a),Dia(b)))==top
print('C fails somewhere:',any(Imp(Dia(a|b),Dia(a)|Dia(b))!=top for a,b in product(ups,ups)))
p=S(['ya','X']); B=Box(p|neg(p)); E=neg(Box(neg(p)))|neg(Box(neg(neg(p))))
F=Imp(Imp(Imp(B,E),B),B); print('upsets',len(ups),'F fails at',sorted(top-F)); assert 'u' not in F
