# equipartite version (Remark 9.7) for vectors a, by CP-SAT
from verify import solve
from itertools import combinations,product
from math import comb,prod
def go(a,sg,n,m):
    part=lambda k:list(combinations(range(n),k))
    X=list(product(*[part(k) for k in a]));sets=[];off=[sum(a[:i]) for i in range(len(a))]
    for Q in product(*[part(k*m) for k in a]):
        S=[]
        for j in range(m):
            S.append(tuple(tuple(q[i*m+(j if sg[o+i]>0 else m-1-j)] for i in range(k)) for q,k,o in zip(Q,a,off)))
        sets.append(S)
    v,o=solve(X,sets,m);f=prod(comb(n,k) for k in a)-prod(comb(max(n-(m-1)*k,0),k) for k in a)
    print("a",a,"P",sg,"n",n,"m",m,"max",v,"formula",f,"optimal" if o else "NOT proved optimal",flush=True);assert v==f or not o
if __name__=="__main__":
    go((2,1),(1,1,1),6,3);go((1,2),(-1,1,1),6,3);go((2,2),(1,1,1,1),5,2);go((2,2),(1,1,1,-1),5,2);go((3,),(1,1,-1),8,2);go((3,1),(1,1,-1,-1),7,2)
