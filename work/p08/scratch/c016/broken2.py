import sys
from math import comb
sys.argv=[sys.argv[0],'4000']
exec(open('broken.py').read().split('NL=')[0])
for k in (1,2):
    a=seq(k)
    for m in range(1,15):
        L=lambda n: sum((-1)**(j+m)*comb(2*m,j)*a[n+j]*a[n+2*m-j] for j in range(2*m+1))
        neg=[n for n in range(0,N-2*m+1) if L(n)<0]
        print("k=%d m=%d negative n:"%(k,m), neg if len(neg)<60 else (neg[:20],'...',neg[-30:]), flush=True)
a=seq(2)
for n in range(104,114):
    m=4
    v=sum((-1)**(j+m)*comb(2*m,j)*a[n+j]*a[n+2*m-j] for j in range(2*m+1))//2
    print(n, v, float(v)/a[n]**2)
