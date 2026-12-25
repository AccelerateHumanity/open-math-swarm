import sys,signal,os,re
from math import gcd,prod,factorial
from sympy.combinatorics import Permutation,PermutationGroup
def ex(n):
    m=re.match(r'([A-Z][a-z]?)(\d+)([+-]?)(?:_(\d+))?$',n);t,a,s,q=m[1],int(m[2]),m[3],int(m[4] or 0)
    if t=='A':return factorial(a)//2
    if t=='M':return {11:7920,12:95040,22:443520,23:10200960,24:244823040}[a]
    if t=='J':return 175560
    if t=='Sz':return a*a*(a*a+1)*(a-1)
    if t=='L':return q**(a*(a-1)//2)*prod(q**i-1 for i in range(2,a+1))//gcd(a,q-1)
    if t=='U':return q**(a*(a-1)//2)*prod(q**i-(-1)**i for i in range(2,a+1))//gcd(a,q+1)
    k=a//2
    if t=='S':return q**(k*k)*prod(q**(2*i)-1 for i in range(1,k+1))//gcd(2,q-1)
    e=1 if s=='+' else -1
    return q**(k*(k-1))*(q**k-e)*prod(q**(2*i)-1 for i in range(1,k))
def h(*a):raise TimeoutError
signal.signal(signal.SIGALRM,h)
for n in sorted(os.listdir('g'),key=lambda n:os.path.getsize('g/'+n)):
    L=open('g/'+n).read().split('\n')[1:]
    try:
        signal.alarm(60);o=PermutationGroup([Permutation(list(map(int,l.split()))) for l in L if l]).order();signal.alarm(0)
        print(n,o,'OK' if o==ex(n) else f'MISMATCH expected {ex(n)}',flush=True)
    except TimeoutError:print(n,'timeout',flush=True)
