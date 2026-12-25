"""Independent check of Conjecture 8: all pairs of letters for n<=4, all pairs containing a
type-(3) letter with a 2-cycle for n=5 (first letter up to conjugacy)."""
import itertools, sys
def allowed(t):
    n=len(t); im=len(set(t))
    if im==n: return 'P'
    if im==n-1: return 'D'
    per=set(range(n))
    for _ in range(n): per={t[x] for x in per}
    # exactly one component is not a cycle; its cycle has length <=2
    roots=set()
    for q in range(n):
        if q not in per:
            x=q
            while x not in per: x=t[x]
            roots.add(frozenset([x,t[x]]) if t[t[x]]==x else None)
    return 'T' if len(roots)==1 and None not in roots else None
def sync(ls,n):
    good=set((i,i) for i in range(n)); ch=True
    while ch:
        ch=False
        for p in itertools.combinations(range(n),2):
            if p not in good and any(tuple(sorted((t[p[0]],t[p[1]]))) in good for t in ls):
                good.add(p); ch=True
    return len(good)==n*(n+1)//2
def primitive(ls,n):
    for p in itertools.combinations(range(n),2):
        par=list(range(n))
        def f(x):
            while par[x]!=x: x=par[x]
            return x
        st=[p]; c=n
        while st:
            x,y=st.pop(); fx,fy=f(x),f(y)
            if fx!=fy:
                par[fx]=fy; c-=1; st+=[(t[x],t[y]) for t in ls]
        if c>1: return False
    return True
for n in range(2,6):
    A=[(t,allowed(t)) for t in itertools.product(range(n),repeat=n)]
    A=[(t,k) for t,k in A if k]
    seen=set(); reps=[]
    for t,k in A:
        if k=='P' or t in seen: continue
        reps.append(t)
        for s in itertools.permutations(range(n)):
            u=[0]*n
            for i in range(n): u[s[i]]=s[t[i]]
            seen.add(tuple(u))
    ns=pr=bad=0
    for t in reps:
        for u,_ in A:
            ls=(t,u)
            if not sync(ls,n):
                ns+=1
                if primitive(ls,n): bad+=1; print('COUNTEREXAMPLE',ls)
            elif primitive(ls,n): pr+=1
    print(n,'letters',len(A),'classes',len(reps),'non-sync',ns,'primitive sync',pr,'counterexamples',bad)
# paper's Figure 2 (left) style control: a primitive non-synchronizing automaton must be detectable
n=5;c=0
T=[t for t in itertools.product(range(5),repeat=5) if len(set(t))==3 and allowed(t) is None]
import random; random.seed(1)
P=list(itertools.permutations(range(5)))
for _ in range(20000):
    ls=(random.choice(T),random.choice(P),random.choice(P))
    if not sync(ls,5) and primitive(ls,5): c+=1
print('control, excluded letters of deficiency 2: primitive non-synchronizing found:',c)
