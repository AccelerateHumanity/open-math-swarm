from t8 import *
W=lambda s:tuple(map(int,s))
D0=[W(x) for x in "012345 012435 013245 014235 021345 021435 024135 024315 024351 024531 102345 102435 103245 104235 120345 120435 123045 123405 123450 123540".split()]
C=[p+(6,) for p in D0 if p not in(W('024531'),W('123540'))]+[W(x) for x in ("0243561","0243651","0246351","0246531","1234560","1234650","1236450","1236540")]
def rep(E,n):
    print(len(E),'target',n*(n-1)//2+1,missing(E,n),'max',is_maximal(E,n),connected(E))
    for a in range(n): print('  el',a,'str',straight(E,a),'deg',deg(E,a),'mincell',min(len(v) for v in cells(E,a).values()))
    print(' '.join(''.join(map(str,p)) for p in sorted(E)))
print(is_cd(C,7),len(addable_closure(C,7)))
E=minext(C,7); rep(E,7)
for a in (5,2):
    for s,v in cells(E,a).items():
        if len(v)==1:
            F=clone(E,a,7,s,1); print(a,sorted(s),len(F),len(addable_closure(F,8)))
