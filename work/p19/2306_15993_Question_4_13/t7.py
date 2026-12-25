from lib import *
import sys,time
random.seed(int(sys.argv[1])); T=float(sys.argv[2]); t0=time.time()
L=[[tuple(map(int,w)) for w in l.split()[2:]] for l in open('nonample6.txt') if l.startswith('NA')]
def deg(D,a):
    return sum(1 for p in D for i in range(len(p)-1) if a in p[i:i+2] and p[i]<p[i+1] and p[:i]+(p[i+1],p[i])+p[i+2:] in D)
def straight(D,a):
    c=0
    for p in D:
        i=p.index(a)
        if i+2<len(p) and p[:i]+(p[i+1],a)+p[i+2:] in D and p[:i]+(p[i+1],p[i+2],a)+p[i+3:] in D: c+=1
    return c
def ext(D,n):
    """random greedy extension; add candidates one at a time, recomputing locally"""
    D=set(D); C=sorted(addable_closure(D,n)-D); random.shuffle(C)
    ts=list(itertools.combinations(range(n),3)); pat=patterns(D,n)
    for p in C:
        new={}
        for t in ts:
            q=trip(p,t)
            if q in pat[t]: continue
            if not laws_ok(pat[t]|{q},t): break
            new[t]=pat[t]|{q}
        else: pat.update(new); D.add(p)
    return D
def score(D,n):
    m=missing(D,n)
    if not m: return None
    r=[]
    for a in {x for t in m for x in t}:
        cs=cells(D,a)
        if min(len(v) for v in cs.values())==1: r.append((straight(D,a),deg(D,a),a))
    return min(r) if r else None
pool=[(score(D,6),len(D),6,set(D)) for D in L]
pool=[x for x in pool if x[0]]
seen=set()
while time.time()-t0<T:
    s,l,n,D=random.choice(pool[:40])
    if n==6 or (n<8 and random.random()<.5):
        k=random.randint(0,n)
        E=ext({p[:k]+(n,)+p[k:] for p in random.sample(sorted(D),random.randint(1,len(D)))} if random.random()<.3 else {p+(n,) for p in D} if random.random()<.5 else {(n,)+p for p in D},n+1); N=n+1
    else:
        E=ext(random.sample(sorted(D),random.randint(len(D)//2,len(D)-1)),n); N=n
    sc=score(E,N)
    if not sc or len(E)>75 or not connected(E): continue
    key=(sc[:2],len(E),N)
    if key in seen: continue
    seen.add(key)
    pool.append((sc,len(E),N,E)); pool.sort(key=lambda x:(x[0][0],x[1]-x[2]*(x[2]-1)//2))
    if sc[0]==0:
        a=sc[2]
        for cs,v in cells(E,a).items():
            if len(v)==1:
                F=clone(E,a,N,cs,1); M=len(addable_closure(F,N+1)-F)
                if M==0: print('CLEAN',N,len(E),'a',a,'deg',sc[1],missing(E,N),sorted(cs),' '.join(''.join(map(str,p)) for p in sorted(E)),flush=True); break
print([(x[0],x[1],x[2]) for x in pool[:8]],len(pool))
