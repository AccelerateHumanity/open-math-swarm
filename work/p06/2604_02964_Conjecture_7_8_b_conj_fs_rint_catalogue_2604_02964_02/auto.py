# state = relational data; steps (join?, g in I,L,R). verify counts & find reachable states
from collections import defaultdict
def cmpd(m,c,I):
    a=m-1
    while a>0 and (a-1) in I: a-=1
    ap=None
    if a>0:
        ap=a-1
        while ap>0 and (ap-1) in I: ap-=1
    z=c[m-1]
    o=z!=m-1
    v=(m>=2 and (m-2) in I and c[m-2]>z)
    A=(z>c[a])-(z<c[a])
    B= 0 if ap is None or z>c[ap] else (2 if c[ap]==m-1 else 1)
    return (o,v,A,B)
def rec(m,c,I):
    return sum(1 for u in range(m) if (u==0 or u-1 not in I) and all(c[u]<c[k] for k in range(u+1,m)))
def steps(m,c,I):
    st=cmpd(m,c,I); o,v,A,B=st
    for j in (1,0):
        for g in "ILR":
            if g=="L" and not o: continue
            if v and g!="R": continue
            if not j and B and g!="R": continue
            if g=="I": d=c+(m,)
            elif g=="R": d=c[:-1]+(m,c[-1])
            else: d=tuple(m if t==m-1 else t for t in c)+(m-1,)
            yield (j,g),(m+1,d,I|{m-1} if j else I)
L=[(1,(0,),frozenset())]
T=defaultdict(set)
for n in range(1,9):
    acc=[x for x in L if not cmpd(*x)[1] and not cmpd(*x)[3]]
    print(n,len(L),len(set(L)),len(acc),sum(rec(*x) for x in acc),len({cmpd(*x) for x in L}))
    N=[]
    for x in L:
        for lab,y in steps(*x):
            T[cmpd(*x)].add((lab,cmpd(*y),rec(*y)-rec(*x))); N.append(y)
    L=N
for s,t in T.items(): print(s,sorted(t,key=str))
