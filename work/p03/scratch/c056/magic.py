# magic positivity test for X_n(b): H-description x_i>=1, sum over any k coords <= sum of top-k of c (c_i=b_1+..+b_i)
import itertools,sys
from fractions import Fraction as F
import sympy as sp
def ehr_counts(n,b,T):
    c=[sum(b[:i+1]) for i in range(n)]
    top=[sum(sorted(c)[n-k:]) for k in range(n+1)]
    res=[]
    for t in range(T+1):
        cnt=0
        def rec(i,xs):
            nonlocal cnt
            if i==n: cnt+=1; return
            for v in range(t, t*c[-1]+1):
                ys=sorted(xs+[v],reverse=True)
                if any(sum(ys[:k])>t*top[k] for k in range(1,len(ys)+1)): break
                rec(i+1,xs+[v])
        rec(0,[]); res.append(cnt)
    return res
tt=sp.symbols('t')
def magic(n,b):
    vals=ehr_counts(n,b,n)
    P=sp.interpolate(list(zip(range(n+1),vals)),tt)
    m=sp.symbols('m0:%d'%(n+1))
    eq=sp.Poly(sum(m[i]*tt**i*(1+tt)**(n-i) for i in range(n+1))-P,tt).all_coeffs()
    s=sp.solve(eq,m); return [s[x] for x in m]
n=int(sys.argv[1]); B=int(sys.argv[2])
bad=0
for b in itertools.product(range(1,B+1),repeat=n):
    mm=magic(n,b)
    if min(mm)<0: bad+=1; print("NEG",b,mm,flush=True)
print("n",n,"B",B,"bad",bad)
print(magic(3,(2,3,1)))
