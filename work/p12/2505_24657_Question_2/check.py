"""Numerical sanity check of both counterexamples and of the finite case (illustration only)."""
from itertools import product
# swap, swap, id, id, ...
F=[{0:1,1:0},{0:1,1:0}]+[{0:0,1:1}]*200
def orbit(F,x):
    o=[]
    for f in F: x=f[x]; o.append(x)
    return o
for a in (0,1):
    o=orbit(F,a); print("swap: images of",a,"cover X:",set(o)=={0,1},"hits of",1-a,":",[i+1 for i,y in enumerate(o) if y==1-a])
o=[]; x=0                       # shifted system f_2,f_3,... = swap, id, id, ...
for f in F[1:]: x=f[x]; o.append(x)
print("f_{2,oo}: images of 0:",set(o),"(never all of X)")
# rotations by 1/n: arcs of radius 1/8 round 0 and 1/2 meet iff ||H_n-1/2||<1/4
h=0.0; last=0; run=0; gaps=[]
for n in range(1,2*10**6):
    h+=1/n; t=h%1
    if .25<t<.75:
        if n-last>1: gaps.append((last,n))
        last=n
print("rotation: gaps between hitting times:",gaps)
