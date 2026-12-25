from lib import *
def deg(D,a):
    D=set(D);return sum(1 for p in D for i in range(len(p)-1) if a in p[i:i+2] and p[i]<p[i+1] and p[:i]+(p[i+1],p[i])+p[i+2:] in D)
def straight(D,a):
    D=set(D);c=0
    for p in D:
        i=p.index(a)
        if i+2<len(p) and p[:i]+(p[i+1],a)+p[i+2:] in D and p[:i]+(p[i+1],p[i+2],a)+p[i+3:] in D: c+=1
    return c
def minext(D,n,rnd=False):
    D=set(D)
    while True:
        C=addable_closure(D,n)-D
        if not C: return D
        best=min(sorted(C,key=lambda x:random.random()),key=lambda r:len(addable_closure(D|{r},n)))
        D|={best}
if __name__=="__main__":
    W=lambda s:tuple(map(int,s))
    D0=[W(x) for x in "012345 012435 013245 014235 021345 021435 024135 024315 024351 024531 102345 102435 103245 104235 120345 120435 123045 123405 123450 123540".split()]
    A=[p+(6,) for p in D0 if p!=W('024531')]+[W(x) for x in ("0243561","0243651","0246351","0246531")]
    print('A cd',is_cd(A,7),'closure',len(addable_closure(A,7)),len(A))
    for k in range(4):
        E=minext(A,7); print(len(E),missing(E,7),'str',straight(E,5),'deg',deg(E,5),min(len(v) for v in cells(E,5).values()))
    B=[p+(6,7) for p in D0 if p not in(W('024531'),W('123540'))]+[W(x+'7') for x in ("0243561","0243651","0246351","0246531")]+[W(x) for x in ("12345076","12345706","12347506","12374506","12375406")]
    print('B cd',is_cd(B,8),'closure',len(addable_closure(B,8)),len(B))
    for k in range(3):
        E=minext(B,8); print(len(E),missing(E,8),'str',straight(E,5),'deg',deg(E,5),min(len(v) for v in cells(E,5).values()))
        print(' '.join(''.join(map(str,p)) for p in sorted(E)),is_maximal(E,8),connected(E))
