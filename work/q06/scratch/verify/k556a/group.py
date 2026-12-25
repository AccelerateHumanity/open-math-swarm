# group-level retraction: B free on x_{j,k}=b_j^{a^k}; check pi(n(u)^{a^m}) = n(y) if m=0 else 1
import random
def red(w):
    o=[]
    for g,e in w:
        if o and o[-1]==(g,-e): o.pop()
        else: o.append((g,e))
    return o
def pi(w,m): # w word in y; substitute u_j=[a,b_j]=x_{j,1}^-1 x_{j,0}, shift m
    o=[]
    for j,e in w:
        u=[((j,1+m),-1),((j,m),1)]
        o+= u if e==1 else [(g,-s) for g,s in reversed(u)]
    return red([(j,s) for (j,k),s in o if k<=0])
for _ in range(3000):
    w=[(random.randrange(3),random.choice((1,-1))) for _ in range(12)]
    for m in range(-5,6): assert pi(w,m)==(red(w) if m==0 else [])
print("group retraction OK")
