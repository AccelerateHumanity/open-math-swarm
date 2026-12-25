import itertools,sys
def sols(mods):
    G=list(itertools.product(*map(range,mods)));n=len(G);idx={g:i for i,g in enumerate(G)}
    add=[[idx[tuple((x+y)%m for x,y,m in zip(a,b,mods))] for b in G] for a in G]
    neg=[idx[tuple((-x)%m for x,m in zip(a,mods))] for a in G]
    # backtracking over subsets via bitmask brute force (n<=20)
    out=[]
    for S in range(1,1<<n):
        el=[i for i in range(n) if S>>i&1]
        if all((S>>add[x][y]&1) or (S>>add[x][neg[y]]&1) for x in el for y in el): out.append(el)
    return G,add,neg,out
fails={}
for mods in [(m,) for m in range(2,19)]+[(2,4),(3,3),(2,6),(4,4),(2,8),(2,2,4),(3,6)]:
    G,add,neg,out=sols(mods)
    for el in out:
        S=set(el);A=[x for x in el if neg[x] not in S]
        if not A: continue
        for a in A:
            for b in A:
                tests={'a-b in S':add[a][neg[b]] in S,'2a-b in A':add[add[a][a]][neg[b]] in A,
                       'a+b notin S (a!=b)':a==b or add[a][b] not in S}
                for k,v in tests.items():
                    if not v: fails.setdefault(k,(mods,[G[i] for i in el],G[a],G[b]))
print(fails)
