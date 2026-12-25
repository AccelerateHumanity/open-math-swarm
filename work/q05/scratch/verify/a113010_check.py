import sys, math
sys.set_int_max_str_digits(0)
try:
    import gmpy2; mpz=gmpy2.mpz
except ImportError:
    mpz=int
D=int(sys.argv[1])
found=[]
# brute force small n directly too
for n in range(0,10**6):
    ds=str(n) if n>0 else ''
    L=len(ds); S=sum(map(int,ds))
    if L**S==n: found.append(('brute',n))
for d in range(2,D):
    lo=mpz(10)**(d-1); hi=lo*10
    # exact: find all s with lo <= d^s < hi
    s=max(0,int((d-1)/math.log10(d))-3)
    p=mpz(d)**s
    assert p<lo
    while p<lo: p*=d; s+=1
    while p<hi:
        st=str(p)
        assert len(st)==d
        if sum(map(int,st))==s: found.append((d,s,int(p) if d<30 else 'big'))
        p*=d; s+=1
print(found)
