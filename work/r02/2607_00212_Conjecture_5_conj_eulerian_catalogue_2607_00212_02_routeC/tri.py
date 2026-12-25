# m=1 mod 3, D=3: positions 0,1,2,3(=0),4 exact; partners of 1,2,4 outside [0,4]
import itertools,arc,win3
win3.M=1
c={};ex=[]
for f in itertools.product(range(3),repeat=3):
    for p in itertools.permutations((0,1,2)):
        P=(1,2,4)
        L=[(0,(1,1)),(1,(1,1)),(2,(1,1)),(0,(1,1))]
        pts=[(4,1)]+[(P[j],(P[j]+f[j])%3) for j in p]
        for q in range(4):
            nx=pts[q+1][1] if q<3 else 1
            L.append((pts[q][0],((nx-pts[q][1])%3,0)))
        r=arc.wins(tuple(L),3);c[r]=c.get(r,0)+1
        if r is None: ex.append((f,p))
print(c,ex)
