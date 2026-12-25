# Enumerate positive solutions of
#   X1^2+X2^2+X3^2 + l3 X1X2 + l1 X2X3 + l2 X3X1 = (3+l1+l2+l3) X1X2X3
# by Vieta jumps from (1,1,1) (complete by Gyoda-Matsushita Thm 1), up to a bound,
# and report pairs (a,b,c),(a,b',c') with a>=b>=c, a>=b'>=c', (b,c)!=(b',c').
import sys
B=int(sys.argv[1]) if len(sys.argv)>1 else 10**5
L=int(sys.argv[2]) if len(sys.argv)>2 else 6
def F(t,l):
    x,y,z=t; l1,l2,l3=l
    return x*x+y*y+z*z+l3*x*y+l1*y*z+l2*z*x-(3+l1+l2+l3)*x*y*z
def sols(l):
    l1,l2,l3=l; k=3+l1+l2+l3
    seen={(1,1,1)}; st=[(1,1,1)]
    while st:
        x,y,z=st.pop()
        for n in [(k*y*z-l3*y-l2*z-x,y,z),(x,k*x*z-l3*x-l1*z-y,z),(x,y,k*x*y-l2*x-l1*y-z)]:
            if max(n)<=B and min(n)>0 and n not in seen:
                assert F(n,l)==0; seen.add(n); st.append(n)
    return seen
found=[]
for l1 in range(L+1):
 for l2 in range(L+1):
  for l3 in range(L+1):
    l=(l1,l2,l3); S=sols(l); d={}
    for (a,b,c) in S:
        if a>=b>=c: d.setdefault(a,set()).add((b,c))
    for a,v in sorted(d.items()):
        if len(v)>1: found.append((a,l,sorted(v)))
found.sort()
for f in found[:40]: print(f)
print(len(found))
