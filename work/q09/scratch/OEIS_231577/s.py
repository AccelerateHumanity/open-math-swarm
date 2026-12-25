from gmpy2 import is_prime as isprime
bad=[]
mn={}
for n in range(2,3001):
    c=0
    for x in range(1,n):
        y=n-x
        if isprime(2**x+y*(y+1)//2): c=1;break
    if not c: bad.append(n)
print("bad",bad)
