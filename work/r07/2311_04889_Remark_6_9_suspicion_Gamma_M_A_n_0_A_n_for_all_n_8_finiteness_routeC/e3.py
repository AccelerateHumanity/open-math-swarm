import sys
from itertools import combinations, permutations
from tc import enum
E=list(combinations(range(5),2)); I={frozenset(e):i for i,e in enumerate(E)}
s=lambda a,b:I[frozenset((a,b))]
rel=[[x+1]*2 for x in range(10)]+[[s(*e)+1,s(*f)+1]*2 for e in E for f in E if e<f and not set(e)&set(f)]
v=[]
for i,j,k,l in permutations(range(5),4): v.append((s(i,j),s(k,l),s(i,k),s(j,l),s(i,l),s(j,k)))
print("order of s-group on 5 points:",enum(10,rel+[[x+1 for x in w] for w in v],[]))
rules={}
def add(a,b): rules.setdefault(a,set()).add(b)
for e in E:
    for f in E:
        if not set(e)&set(f): add((s(*e),s(*f)),(s(*f),s(*e)))
for w in v:
    for r in range(6):
        u=w[r:]+w[:r]
        for z in (u,u[::-1]):
            for k in (1,2,3,4,5): add(z[:k],z[k:][::-1])
rules={a:[b for b in bs if b!=a] for a,bs in rules.items()}
def red(w):
    o=[]
    for x in w:
        if o and o[-1]==x:o.pop()
        else:o.append(x)
    return tuple(o)
def nb(w,L):
    for i in range(len(w)):
        for k in range(1,min(5,len(w)-i)+1):
            for b in rules.get(w[i:i+k],()):
                z=red(w[:i]+b+w[i+k:])
                if len(z)<=L: yield z
def search(a,b,L,cap=6000000):
    A={a:None};B={b:None};fa=[a];fb=[b]
    while fa and fb and len(A)+len(B)<cap:
        if len(fa)<=len(fb): F,S,O=fa,A,B
        else: F,S,O=fb,B,A
        N=[]
        for w in F:
            for z in nb(w,L):
                if z not in S:
                    S[z]=w;N.append(z)
                    if z in O:
                        p=[z]
                        while A[p[-1]] is not None:p.append(A[p[-1]])
                        p=p[::-1];q=z
                        while B[q] is not None:q=B[q];p.append(q)
                        return p
        if F is fa: fa=N
        else: fb=N
    print("fail",L,len(A),len(B)); 
nm=lambda w:' '.join('%d%d'%(E[x][0]+1,E[x][1]+1) for x in w)
for L in (5,6,7,8):
  for a,b in (((s(0,1),s(1,2)),(s(1,2),s(2,0))),((s(0,1),s(1,2),s(0,1)),(s(0,2),)),((s(0,1),s(1,2),s(0,1)),(s(1,2),s(0,1),s(1,2)))):
    p=search(a,b,L,3000000)
    if p:
        print(L,len(p)-1); [print("  ",nm(w)) for w in p]
