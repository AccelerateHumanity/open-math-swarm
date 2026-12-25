# Problem 21: d(n)<=min sqrt(m)+d(n-m), Hadamard m; two sets of orders
import math
N=20000
def run(S,name):
    d=[0,1,1,1.8]+[9e9]*(N)
    S=sorted(S)
    for n in range(4,N):
        d[n]=min(math.sqrt(m)+d[n-m] for m in S if m<=n and m>n/3)
    r=sorted(((d[n]/math.sqrt(n),n) for n in range(1,N)),reverse=True)[:6]; print(name,r, 'max n>=700',max((d[n]/math.sqrt(n),n) for n in range(700,N)))
run([m for m in range(4,N,4) if m!=668],'4k')
base=[1,3,5,7]; run([b*2**a for b in base for a in range(0,15) if b*2**a%4==0 and b*2**a<N],'1,3,5,7 *2^a')
