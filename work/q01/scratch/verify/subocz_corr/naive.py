# no pruning, no symmetry, no F: exact max zero-sum-free size for |G|<=20
import d
def mx(g):
    import itertools
    E=list(itertools.product(*map(range,g)));z=(0,)*len(g);best=0
    ad=lambda a,b:tuple((x+y)%m for x,y,m in zip(a,b,g))
    def go(i,S,c):
        nonlocal best;best=max(best,c)
        for j in range(i,len(E)):
            T={ad(s,E[j]) for s in S}
            if z not in T: go(j+1,S|T,c+1)
    go(1,{z},0);return best
for n in range(2,25):
    for g in d.groups(n):
        m=mx(g);assert d.run(m,g) and not d.run(m+1,g),(g,m)
print("NAIVE OK")
