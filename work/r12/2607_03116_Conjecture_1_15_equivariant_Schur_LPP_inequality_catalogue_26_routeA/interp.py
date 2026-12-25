# exact check of  s_lam(x;y) = sum_J s_lam(y_J;y) prod_i prod_{l not in J}(x_i-y_l) / prod_{j in J,l not in J}(y_j-y_l)   (writeup, eq. (2))
import itertools,random
from fractions import Fraction as Fr
def s(lam,x,y,k):
    cells=[(i,j) for i in range(k) for j in range(lam[i])]
    def rec(t,T):
        if t==len(cells): return Fr(1)
        i,j=cells[t]; r=Fr(0)
        for v in range(max(T.get((i,j-1),1),T.get((i-1,j),0)+1),k+1):
            T[i,j]=v; r+=(x[v-1]-y[v+j-i])*rec(t+1,T); del T[i,j]
        return r
    return rec(0,{})
random.seed(1);c=0
for k,m in((1,3),(2,2),(2,3),(3,2)):
    n=k+m; y=[None]+[Fr(v) for v in random.sample(range(-50,50),n+k+m)]; x=[Fr(random.randint(-99,99),7) for _ in range(k)]
    for lam in itertools.product(range(m,-1,-1),repeat=k):
        if any(lam[i]<lam[i+1] for i in range(k-1)): continue
        t=Fr(0)
        for J in itertools.combinations(range(1,n+1),k):
            Q=[l for l in range(1,n+1) if l not in J]; p=s(lam,[y[j] for j in J],y,k)
            for l in Q:
                for a in x: p*=a-y[l]
                for j in J: p/=y[j]-y[l]
            t+=p
        assert t==s(lam,x,y,k); c+=1
print('interpolation identity verified in',c,'cases')
