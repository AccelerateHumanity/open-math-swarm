"""Independent checks (paper convention: products read left to right).
A. brute force over all labelled alpha for sigma0, N<=3 (transitive, all faces of degree 4).
B. all lattice quotients Z^2/L with N<=30 : #cyc(rho)>=4, four darts of every vertex in 4 cycles,
   and for N<=8 which are prime (Defs 2.8, 2.10, 2.11 of arXiv:2601.15512)."""
from itertools import combinations
def cyc(p):
    lab=[-1]*len(p);k=0
    for i in range(len(p)):
        if lab[i]<0:
            j=i
            while lab[j]<0: lab[j]=k;j=p[j]
            k+=1
    return k,lab
def typ4(p): return all(p[i]!=i and p[p[i]]!=i and p[p[p[p[i]]]]==i for i in range(len(p)))
def trans(s,a):
    seen={0};st=[0]
    while st:
        x=st.pop()
        for y in(s[x],a[x]):
            if y not in seen: seen.add(y);st.append(y)
    return len(seen)==len(s)
def rho(s,a): return [a[s[s[i]]] for i in range(len(s))]
def ok(s,a):
    k,l=cyc(rho(s,a))
    assert k>=4 and all(len({l[i],l[s[i]],l[s[s[i]]],l[s[s[s[i]]]]})==4 for i in range(len(s)))
    return k
def matchings(L):
    if not L: yield [];return
    x=L[0]
    for i in range(1,len(L)):
        for m in matchings(L[1:i]+L[i+1:]): yield [(x,L[i])]+m
for N in(1,2,3):
    s=[4*(i//4)+(i+1)%4 for i in range(4*N)];cnt=0;mn=99
    for m in matchings(list(range(4*N))):
        a=[0]*(4*N)
        for x,y in m:a[x]=y;a[y]=x
        if typ4([a[s[i]] for i in range(4*N)]) and trans(s,a): cnt+=1;mn=min(mn,ok(s,a))
    print("brute N",N,"maps",cnt,"min #cyc rho",mn)
def prime(s,a):
    n=len(s);k,l=cyc(rho(s,a));comp=[min(l[i],l[a[i]]) for i in range(n)]
    E=[(i,a[i]) for i in range(n) if i<a[i]]
    for cut in combinations(range(len(E)),2):
        p=list(range(n//4))
        def f(x):
            while p[x]!=x:x=p[x]
            return x
        for j,(x,y) in enumerate(E):
            if j not in cut:p[f(x//4)]=f(y//4)
        if len({f(x) for x in range(n//4)})>1:return False
    if k>=4:
        for K in set(comp):
            if sum(1 for v in range(n//4) if K in comp[4*v:4*v+4] and len(set(comp[4*v:4*v+4]))>1)<=1:return False
    return True
tot=0
for N in range(1,31):
    np=nq=0
    for p in range(1,N+1):
        if N%p: continue
        q=N//p
        for r in range(p):   # lattice <(p,0),(r,q)>
            def red(x,y):
                t=y//q; return (x-t*r)%p+p*(y-t*q)
            s=[];a=[]
            for v in range(N):
                x,y=v%p,v//p
                for d,(dx,dy) in enumerate(((1,0),(0,1),(-1,0),(0,-1))):
                    s.append(4*v+(d+1)%4);a.append(4*red(x+dx,y+dy)+(d+2)%4)
            assert all(a[a[i]]==i for i in range(4*N)) and typ4([a[s[i]] for i in range(4*N)]) and trans(s,a)
            ok(s,a);nq+=1
            if N<=8 and prime(s,a):np+=1
    tot+=nq
    if N<=8:print("lattice N",N,"quotients",nq,"prime",np)
print("lattice quotients N<=30 all pass:",tot)
