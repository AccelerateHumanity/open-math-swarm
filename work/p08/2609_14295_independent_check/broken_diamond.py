from math import comb
N=140;k=2
def mul(s,e):   # times (1-q^e)
    for i in range(N-1,e-1,-1): s[i]-=s[i-e]
def div(s,e):
    for i in range(e,N): s[i]+=s[i-e]
s=[1]+[0]*(N-1)
for n in range(1,N):
    for e in (2*n,(2*k+1)*n):
        if e<N: mul(s,e)
    for _ in range(3): div(s,n)
    e=(4*k+2)*n
    if e<N: div(s,e)
r=4
L=lambda n: sum((-1)**(m+r)*comb(2*r,m)*s[n+m]*s[n+2*r-m] for m in range(2*r+1))
print(s[:12]); print('L4(109)*1/2',L(109)//2,'negative n:',[n for n in range(N-9) if L(n)<0][-6:])
