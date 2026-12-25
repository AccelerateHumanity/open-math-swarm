import gmpy2, sys, time
from gmpy2 import mpz
def primerange(a,b):
    p=gmpy2.next_prime(a-1)
    while p<b:
        yield int(p); p=gmpy2.next_prime(p)
t=time.time()
for p in primerange(3, int(sys.argv[1])):
    P=mpz(p)
    s=sum(mpz(k)**(p-1) for k in range(1,p))
    sq=(s-(p-1))//P
    assert (s-(p-1))%P==0
    f=gmpy2.fac(p-1)+1; assert f%P==0
    w=f//P
    num=sq-w
    assert num%P==0
    L=abs(num//P)
    r=gmpy2.is_prime(L,5)
    if r or p<20: print(p, L if p<20 else 'digits=%d'%len(str(L)), r, flush=True)
print("done", time.time()-t, flush=True)
