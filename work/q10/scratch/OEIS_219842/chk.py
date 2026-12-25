from sympy import isprime
N=4000
def ok(n,m,main=False):
    for x in range(1,n//2+1):
        P=2*x*(n-x)
        if main:
            if isprime(P+1): return True
        elif P>m and isprime(P+m) and isprime(P-m): return True
    return False
print("main fails",[n for n in range(2,N) if not ok(n,0,True)])
for m in [1,3,5,7,9,11]:
    f=[n for n in range(1,N) if not ok(n,m)]
    print(m,"last fail",f[-1] if f else None)
