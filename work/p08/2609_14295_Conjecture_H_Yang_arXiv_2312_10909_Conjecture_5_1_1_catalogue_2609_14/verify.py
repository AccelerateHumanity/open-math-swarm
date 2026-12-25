"""Independent check of the six counterexamples. p and pbar come from Euler-product DP (no pentagonal/square recurrence)."""
from math import comb
M=3920
p=[1]+[0]*M
for e in range(1,M+1):
    for i in range(e,M+1): p[i]+=p[i-e]
b=p[:]
for e in range(1,M+1):
    for i in range(M,e-1,-1): b[i]+=b[i-e]
assert p[100]==190569292 and b[:6]==[1,2,4,8,14,24]
def d(a,k,n): return sum((-1)**(k-i)*comb(k,i)*a[n+i] for i in range(k+1))
def L(a,k,m,n): return sum((-1)**(j+m)*comb(2*m,j)*d(a,k,n+j)*d(a,k,n+2*m-j) for j in range(2*m+1))
for name,a,k,m,n,t in [('p',p,3,4,2162,1767),('p',p,4,5,3898,2346),('pbar',b,1,9,2151,2146),('pbar',b,2,8,1860,1859),('pbar',b,2,11,3873,3785),('pbar',b,3,6,1129,1126)]:
    v=L(a,k,m,n); assert v%2==0
    print(name,'k',k,'m',m,'printed',t,'n',n,'L_m negative:',v<0,'digits',len(str(abs(v//2))),'L/a^2 = %.3e'%(v/2/d(a,k,n)**2 if len(str(abs(v)))<300 else 0))
v=L(b,3,6,1129)//2; print('L_6(D^3 pbar)(1129) =',v)
