from math import gcd
def rep(n,a,b):
    return any((n-a*x)%b==0 and gcd(x,(n-a*x)//b)==1 for x in range(n//a+1))
def g(a,b,N):  # largest non-representable below N (N should exceed the paper's bound)
    return max(n for n in range(N) if not rep(n,a,b))
print(g(770,3,200000), g(770,9,400000))
