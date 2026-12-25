from math import comb
N=2200
p=[1]+[0]*(N-1)
for e in range(1,N):
    for i in range(e,N): p[i]+=p[i-e]
a=p
for _ in range(3): a=[a[i+1]-a[i] for i in range(len(a)-1)]
m=4
L=lambda n: sum((-1)**(j+m)*comb(2*m,j)*a[n+j]*a[n+2*m-j] for j in range(2*m+1))
neg0=[n for n in range(1700,1770) if L(n)<0]; print(neg0)
neg=[n for n in range(len(a)-2*m) if L(n)<0]
print('p(100)',p[100],'last negative n for L_4(D^3 p):',neg[-4:], 'violations beyond 1767:',sum(n>=1767 for n in neg))
