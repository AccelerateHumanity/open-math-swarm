# Looks for 4-valent Cayley counterexamples on S_3 x Z_4 and D_12 (order 24) with own code.
from itertools import combinations, product
from collections import Counter
def run(name,V,M,e):
    inv={g:next(h for h in V if M(g,h)==e) for g in V}
    cl=sorted({frozenset((g,inv[g])) for g in V if g!=e},key=sorted);hits=[]
    for k in range(1,5):
        for C in combinations(cl,k):
            S=[x for c in C for x in c]
            if len(S)!=4: continue
            l={e:0};f=[e]
            while f:
                n=[]
                for x in f:
                    for c in S:
                        y=M(x,c)
                        if y not in l:l[y]=l[x]+1;n.append(y)
                f=n
            if len(l)<24: continue
            nt=True;ul=True
            for g in V:
                h=Counter(l[x]-l[M(inv[g],x)] for x in V)
                if sum(c*((k>0)-(k<0)) for k,c in h.items()): nt=False;break
                if any(h[k]!=h[-k] for k in list(h)): ul=False
            if nt and not ul: hits.append(S)
    print(name,'4-valent counterexamples:',len(hits),hits[:1])
D=lambda n:(list(product(range(n),range(2))),lambda x,y:((x[0]+(-1)**x[1]*y[0])%n,(x[1]+y[1])%2))
V,M=D(12);run('D_12 (order 24)',V,M,(0,0))
V3,M3=D(3);run('S_3 x Z_4',[(a,z) for a in V3 for z in range(4)],lambda x,y:(M3(x[0],y[0]),(x[1]+y[1])%4),((0,0),0))
V4,M4=D(4);run('D_4 x Z_3',[(a,z) for a in V4 for z in range(3)],lambda x,y:(M4(x[0],y[0]),(x[1]+y[1])%3),((0,0),0))
V6,M6=D(6);run('D_6 x Z_2',[(a,z) for a in V6 for z in range(2)],lambda x,y:(M6(x[0],y[0]),(x[1]+y[1])%2),((0,0),0))
dic=lambda n:([(i,j) for i in range(2*n) for j in range(2)],lambda x,y:((x[0]+(-1)**x[1]*y[0]+n*(x[1]&y[1]))%(2*n),(x[1]+y[1])%2))
V,M=dic(6);run('Dic_6',V,M,(0,0))
