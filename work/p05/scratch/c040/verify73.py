from math import gcd
def nonrep(n,a,b):
    return all(gcd((n-b*y)//a, y)!=1 for y in range(n//b+1) if (n-b*y)%a==0)
a=1939938
print(a==2*3*7*11*13*17*19, [c for c in range(6,24) if gcd(c,a)==1])
print(nonrep(895859370,a,23), nonrep(148826202,a,5))
print(895859370/148826202)
