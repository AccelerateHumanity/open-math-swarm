from gauge import *
import sys
seq=[];R=[(0,0),(1,1),(2,2)]
from itertools import product
out={}
for P in R:
    for x in C:
        v=(P[0]+x[0],P[1]+x[1]); e=(rot(x)[0]-x[0],rot(x)[1]-x[1]); r=(v[0]+e[0]+e[1],v[1]-e[0])
        if r not in R: out[v]=e
v=(0,-1); V=[v]
while True:
    e=out[v]; v=(v[0]+e[0],v[1]+e[1]); V.append(v)
    if v==V[0]: break
print(V)
