from math import comb
import sys
sys.argv=['x','1','p']
src=open('yangdiff.py').read().split('TL=')[0]
exec(src)
p=partitions(4200); pb=overpartitions(4200)
print("pbar start",pb[:8])
def L(a,m,n): return sum((-1)**(j+m)*comb(2*m,j)*a[n+j]*a[n+2*m-j] for j in range(2*m+1))//2
for (name,base,k,m,lo,hi) in [('p',p,3,4,1760,2170),('p',p,4,5,2340,3905),('pb',pb,1,9,2140,2160),('pb',pb,2,8,1855,1866),('pb',pb,2,11,3780,3880),('pb',pb,3,6,1120,1135),('pb',pb,4,4,580,592)]:
    a=fdiff(base,k)
    neg=[n for n in range(lo,hi) if L(a,m,n)<0]
    n0=neg[-1]
    print(name,k,m,"negatives(fwd idx) count",len(neg),"first",neg[:3],"last",neg[-3:], "L(last)/a^2=%.3e"%(L(a,m,n0)/a[n0]**2))
