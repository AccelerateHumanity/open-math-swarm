from itertools import combinations, permutations
from tc import enum
def pres(M):
    E=list(combinations(range(M),2)); I={frozenset(e):i for i,e in enumerate(E)}
    s=lambda a,b:I[frozenset((a,b))]+1
    rel=[[x]*2 for x in range(1,len(E)+1)]+[[s(*e),s(*f)]*2 for e in E for f in E if e<f and not set(e)&set(f)]
    rel+=[[s(i,j),s(k,l),s(i,k),s(j,l),s(i,l),s(j,k)] for i,j,k,l in permutations(range(M),4)]
    return E,s,rel
for M in (5,6,7):
    E,s,rel=pres(M)
    print(M,"index of <s12,s23>",enum(len(E),rel,[[s(0,1)],[s(1,2)]],3000000),"index <s12>",enum(len(E),rel,[[s(0,1)]],3000000),flush=True)
