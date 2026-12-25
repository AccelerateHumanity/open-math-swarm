import sympy as sp
N,th,c,b,k=sp.symbols('N theta c b k',nonnegative=True)
al=1/c; be=al+b
r=N+th+2*c; q=al*r; p=be*r
ga=2*be/al-1
s=th+k
S=sp.summation(al*s*(be*s+ga)/2,(k,0,N-1))
T=(p-1)*(q-2)*(r-3)/6
D=sp.simplify(sp.expand((S-T)*c))
D=sp.expand(D)
print(sp.collect(D,b))
