from math import comb
N=1900
# prod (1-q^n)^-2 * prod_{5 not | n} (1+q^n) = sum Delta_2(n) q^n, exact integers
s=[1]+[0]*(N-1)
for n in range(1,N):
    for _ in range(2):
        for i in range(n,N): s[i]+=s[i-n]
    if n%5:
        for i in range(N-1,n-1,-1): s[i]+=s[i-n]
print(s[:12])
def L(r,n):
    t=sum((-1)**(m+r)*comb(2*r,m)*s[n+m]*s[n+2*r-m] for m in range(2*r+1))
    assert t%2==0; return t//2
print(L(4,109))
for r,N0 in((4,106),(11,1781)): print(r,N0,[n for n in range(N0,N-2*r) if L(r,n)<0])
