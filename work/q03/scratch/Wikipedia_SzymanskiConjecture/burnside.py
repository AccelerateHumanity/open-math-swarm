# expected number of (A,t): A in GL_n(2) up to coordinate permutation, t mod im(A+I)
import sys
from itertools import permutations
def rank(r):
    r=list(r);k=0
    while r:
        p=r.pop()
        if p:
            k+=1;l=p&-p;r=[x^p if x&l else x for x in r]
    return k
n=int(sys.argv[1]);tot=0;ct={}
for p in permutations(range(n)):
    seen=set();ty=[]
    for i in range(n):
        if i not in seen:
            c=0;j=i
            while j not in seen:seen.add(j);j=p[j];c+=1
            ty.append(c)
    ty=tuple(sorted(ty))
    if ty in ct:ct[ty][0]+=1
    else:ct[ty]=[1,p]
gl=1
for i in range(n):gl*=2**n-2**i
for ty,(m,p) in ct.items():
    if ty==(1,)*n:tot+=2*gl;continue   # sum of fixed vectors = |GL| * 2 orbits
    orb=[];seen=set()
    for i in range(n):
        for j in range(n):
            if (i,j) in seen:continue
            b=[0]*n;a,c=i,j
            while (a,c) not in seen:seen.add((a,c));b[a]|=1<<c;a,c=p[a],p[c]
            orb.append(b)
    cur=[0]*n;w=0
    for g in range(1,2**len(orb)):
        b=orb[(g&-g).bit_length()-1];cur=[x^y for x,y in zip(cur,b)]
        if rank(cur)==n:w+=2**(n-rank([x^(1<<i) for i,x in enumerate(cur)]))
    tot+=m*w
f=1
for i in range(n):f*=i+1
print(n,tot,f,tot/f)
