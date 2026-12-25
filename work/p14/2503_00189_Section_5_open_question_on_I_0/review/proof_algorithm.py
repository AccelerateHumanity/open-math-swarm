"""Runs the proof of solution.lean as an algorithm on random digraphs of out-degree <=3, asserting each claim."""
import random, collections
stat=collections.Counter()
def bip(U,N):                      # 2-colouring of the underlying graph on U, or None
    adj={x:set() for x in U}
    for x in U:
        for y in N[x]&U: adj[x].add(y); adj[y].add(x)
    s={}
    for r in U:
        if r in s: continue
        s[r]=0; st=[r]
        while st:
            x=st.pop()
            for y in adj[x]:
                if y not in s: s[y]=1-s[x]; st.append(y)
                elif s[y]==s[x]: return None
    return s
def closure(x,U,N):
    S={x}; st=[x]
    while st:
        for y in N[st.pop()]&U:
            if y not in S: S.add(y); st.append(y)
    return S
def goodpart(U,N):                 # a terminal strong component of U (smallest closed set); must be bipartite
    S=min((closure(x,U,N) for x in U),key=len); s=bip(S,N)
    assert s is not None; return S,s
def part(A,N):
    if not A: return {}
    ind={v:{u for u in A if v in N[u]} for v in A}
    v=min(A,key=lambda v:(len(ind[v]),v))
    if len(ind[v])<=2:
        stat['low']+=1; c=part(A-{v},N); c[v]=min(set(range(3))-{c[u] for u in ind[v]}); return c
    assert all(len(ind[u])==3 for u in A)
    M={x:(ind[x]|(N[x]&A)) for x in A}; assert all(len(M[x])<=6 for x in A)
    H=A-{v}; order=[]
    while True:
        x=next((x for x in H if not M[x]<=H),None)
        if x is None: break
        order.append(x); H=H-{x}
    if H:
        stat['closed']+=1; assert all(M[x]<=H for x in H); c=part(H,N); c.update(part(A-H,N)); return c
    stat['sixcol']+=1; f={}
    for x in reversed(order): f[x]=min(set(range(6))-{f[y] for y in M[x] if y in f})
    free=[k for k in range(6) if k not in {f[u] for u in ind[v]}]; i,j=free[:2]
    rest=[k for k in range(6) if k not in(i,j)]; g={i:0,j:0,rest[0]:1,rest[1]:1,rest[2]:2,rest[3]:2}
    c={x:g[f[x]] for x in f}; c[v]=0; return c
def maj2(U,p,N):                   # p: dict on V\U
    p=dict(p); U=set(U)
    while U:
        for x in U:
            b=next((b for b in(0,1) if 2*sum(y not in U and p[y]==b for y in N[x])>=len(N[x])),None)
            if b is not None: p[x]=1-b; U=U-{x}; stat['forced']+=1; break
        else:
            S,s=goodpart(U,N); stat['bipstep']+=1
            for x in S: p[x]=s[x]
            U=U-S
    return p
def run(N):
    V=set(N); c=part(V,N); F={}
    for i in range(3):
        X={x for x in V if c[x]==i}
        f=maj2(X,{y:int(c[y]!=(i+1)%3) for y in V-X},N)       # 1 = colour i+1, 0 = colour i+2
        for x in X: F[x]=(i+1)%3 if f[x] else (i+2)%3
    assert all(2*sum(F[y]==F[x] for y in N[x])<=len(N[x]) for x in V)
random.seed(7)
def perm_reg(n):
    while True:
        P=[random.sample(range(n),n) for _ in range(3)]
        N={x:{p[x] for p in P} for x in range(n)}
        if all(len(N[x])==3 and x not in N[x] for x in N): return N
for t in range(4000):
    n=random.randint(4,8); k=t%4
    if k==0: N={x:set(random.sample([y for y in range(n) if y!=x],random.choice([0,1,3,3,3]))) for x in range(n)}
    elif k==1: N=perm_reg(random.randint(4,30))
    elif k==2:                      # disjoint 3-regular pieces, exercises the closed case
        N={};o=0
        for _ in range(3):
            q=perm_reg(random.randint(4,8)); N.update({x+o:{y+o for y in s} for x,s in q.items()}); o+=len(q)
    else: N={x:{(x+d)%7 for d in random.choice([(1,2,4),(1,2,3)])} for x in range(7)}
    run(N)
print("all assertions passed on 4000 digraphs",dict(stat))
