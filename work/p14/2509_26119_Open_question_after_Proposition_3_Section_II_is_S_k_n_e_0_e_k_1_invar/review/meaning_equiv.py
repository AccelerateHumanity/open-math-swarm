# d(s_j,s'_j)<=2e_j for all j  <=>  a common output exists of the form y[t] in {s[t],s'[t]} (always a valid word).
import itertools
row=lambda s,j,k:[k-j<=a for a in s]
d=lambda a,b:sum(x!=y for x,y in zip(a,b))
for k,n in [(1,4),(2,4),(3,4),(4,3),(5,3)]:
    W=list(itertools.product(range(k+1),repeat=n)); bad=c=0
    for s,u in itertools.combinations(W,2):
        e=[(d(row(s,j,k),row(u,j,k))+1)//2 for j in range(k)]  # least budgets allowed by the distance criterion
        c+=1
        bad+=not any(all(d(row(z,j,k),row(y,j,k))<=e[j] for z in(s,u) for j in range(k)) for y in itertools.product(*zip(s,u)))
    print(k,n,"pairs",c,"failures",bad)
