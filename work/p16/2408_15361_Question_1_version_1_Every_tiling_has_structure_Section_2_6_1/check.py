"""Check on a window that the counterexample is a tiling, and the chain x -> x+4 -> x+9."""
A=(0,1,5);R=(0,4,5)
def T(n):
    for i in range(-n,0): yield from ((9*i,A),(9*i+2,R),(9*i+3,A))
    yield from ((0,A),(2,A),(4,R),(6,R))
    for i in range(n): yield from ((12+9*i,A),(14+9*i,R),(15+9*i,A))
n=300; cov={}
for t,S in T(n):
    for s in S:
        assert t+s not in cov; cov[t+s]=(t,S)
assert sorted(cov)==list(range(-9*n,12+9*n))
for x in range(-9*n,-20):
    if x%9==2:
        assert cov[x]==cov[x+4]==(x,R)
        y=x+4+9*(n//2)+9*((-x)//9)        # same residue, on the right
        assert y>=12 and cov[y]==cov[y+5]
print("ok")
