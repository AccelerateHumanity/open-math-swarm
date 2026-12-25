import sys
from kron import *; from lr import *
def conj(l): return tuple(sum(1 for y in l if y>i) for i in range(l[0])) if l else ()
B={1:{(1,):1},2:{(2,1):1,(3,):1,(1,1,1):1}}
P={1:1,2:1}
G={1:B[1],2:dict(square((2,1)))}
def h1(b,k): return mulh(Counter(b),k)
for m in range(3,8):
    N=m*(m+1)//2; P[m]=(N//(2*m-1))*P[m-2]
    K=Counter({():1})
    for k in range(m,0,-1): K=mulh(K,k)
    a=h1(B[m-1],m); G[m]=dict(square(stair(m),True)) if m<=7 else None
    two=Counter()
    if m>=3 and m<=6:
        for nu in parts(2*m-1):
            if len(nu)<=4:
                for l,c in mulschur(Counter(B[m-2]),nu).items(): two[l]+=c
    B[m]={l:max(K.get(conj(l),0),a.get(l,0),two.get(l,0)) for l in parts(N)}
    fr=h1(G[m-1],m)
    c=chi(hookD(m))
    print('m',m,'P',P[m],'max|chi|',max(map(abs,c.values())))
    print(' full row recursion violations',[(l,fr[l],G[m][l]) for l in fr if fr[l]>G[m][l]][:5])
    print(' smallest g',sorted((v,l) for l,v in G[m].items() if len(l)<=l[0])[:8])
    s=[(max(B[m][l],B[m][conj(l)]),l) for l in B[m] if len(l)<=l[0]]
    print(' smallest maxB',sorted(s)[:12])
    print(' smallest B', sorted((v,l) for l,v in B[m].items())[:14])
    print(' B>G?',[l for l in B[m] if B[m][l]>G[m][l]][:4],flush=True)
