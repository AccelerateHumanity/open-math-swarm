"""Independent checks for writeup.md.
1 lemma T: for every reachable state s and m<=5, #objects(s) per type word (straight from the definition) = transfer count
2 relations R1-R3 on all states reached in <=6 steps (functionals tested as formal sums)
3 brute force on S_n: Conjecture parts (A),(B); type-word distribution = transfer count
4 classes of S_4 for Destop, n<=7 (non-equivalences)"""
from itertools import permutations, combinations, product
from collections import Counter
# ---- transfer systems. state: list, head = last segment; () = no segment
def D_A(s):
    if len(s)<2: return []
    b,t=s[0],s[1:]
    return ([(1,)+t,t] if b else [])+[(0,)+x for x in D_A(t)]
def U_A(s): return [(1,)+s,s]+[(0,)+x for x in D_A(s)] if s else []
inc=lambda x:(x[0]+1,)+x
def D_B(s):
    if len(s)<2 or s[0]==0: return []
    d,t=s[0],s[1:]
    return [(1,)+t,(0,)+t[1:]]+[inc(x) for x in D_B((d-1,)+t[1:])]
def U_B(s): return [(1,)+s,(0,)+s[1:]]+[inc(x) for x in D_B(s)] if s else []
def M(s): return [s,s[1:]] if s else []
OPS={'A':dict(M=M,D=D_A,U=U_A),'B':dict(M=M,D=D_B,U=U_B)}
def run(sy,w,v):
    for t in w:
        r=Counter()
        for s,m in v.items():
            for x in OPS[sy][t](s): r[x]+=m
        v=r
    return v
def cnt(sy,w,s): return run(sy,w,Counter({s:1}))[()]
def types(X):
    p=[x for g in X for x in g]; r={}
    for g_i,g in enumerate(X):
        for i,x in enumerate(g):
            pos=p.index(x)
            if all(y<x for y in p[pos+1:]): r[x]='M'
            elif i==len(g)-1 or g[i+1]<x: r[x]='D'
            else: r[x]='U'
    return ''.join(r[x] for x in sorted(r))
def occ(p,pat):
    for c in combinations(range(len(p)),len(pat)):
        q=[p[i] for i in c]
        if all((q[a]<q[b])==(pat[a]<pat[b]) for a in range(len(pat)) for b in range(a)): yield c
def good(sy,s,X):
    p=[x for g in X for x in g]; seg=[i for i,g in enumerate(X) for _ in g]; k=len(X)
    if any(True for _ in occ(p,(2,3,1,4) if sy=='A' else (3,1,2,4))): return False
    if sy=='A':
        if any(seg[c[1]]<seg[c[2]] for c in occ(p,(1,2,3))): return False
        e=s[::-1][1:]   # e[j] bit of segment j (0-based), j<k-1
        return all(e[j] or min(X[j])>max(max(g) for g in X[j+1:]) for j in range(k-1))
    if any(seg[c[0]]<seg[c[1]] for c in occ(p,(2,1,3))): return False
    e=s[::-1]           # e[h]=number of unconstrained earlier segments
    return all(min(X[i])>max(X[h]) for h in range(k) for i in range(h-e[h]))
def reach(sy,d):
    lev={(0,)}; al=set(lev)
    for _ in range(d):
        lev={x for s in lev for t in 'MDU' for x in OPS[sy][t](s)}; al|=lev
    return al
if __name__=='__main__':
    for sy in 'AB':
        n=0
        for s in reach(sy,4)-{()}:
            k=len(s)
            for m in range(k,6):
                C=Counter()
                for p in permutations(range(1,m+1)):
                    for cut in combinations(range(1,m),k-1):
                        c=(0,)+cut+(m,); X=[p[c[i]:c[i+1]] for i in range(k)]
                        if good(sy,s,X): C[types(X)]+=1
                for w in product('MDU',repeat=m):
                    w=''.join(w); assert C[w]==cnt(sy,w,s),(sy,s,w)
                n+=1
        print('lemma T',sy,'ok on',n,'(state,m) pairs')
        R=[{'UM':1,'U':-1,'D':-1,'M':-1},{'UDM':1,'UD':-1,'DD':-1,'DM':-1,'M':-1},{'UDD':1,'DUD':-1,'UD':-1,'DU':1}]
        S=reach(sy,6)
        for r in R:
            for s in S:
                t=Counter()
                for w,c in r.items():
                    for x,m in run(sy,w,Counter({s:1})).items(): t[x]+=c*m
                assert not any(t.values())
        print('relations',sy,'ok on',len(S),'states')
    for n in range(1,9):
        T={}; De={}
        for name,pat in (('A',(2,3,1,4)),('B',(3,1,2,4))):
            C=Counter(); E=Counter(); F=Counter()
            for p in permutations(range(1,n+1)):
                if next(occ(p,pat),None) is None:
                    C[types([p])]+=1; E[tuple(sorted(p[i] for i in range(n-1) if p[i]>p[i+1]))]+=1
                    q=[n+1-x for x in p]; F[tuple(sorted(q[i] for i in range(n-1) if q[i]>q[i+1]))]+=1
            T[name]=C; De[name]=(E,F)
            assert all(C[''.join(w)]==cnt(name,w,(0,)) for w in product('MDU',repeat=n))
        assert T['A']==T['B'] and De['A']==De['B']; print('S_n ok',n,sum(T['A'].values()),flush=True)
    sig={pat:[] for pat in permutations((1,2,3,4))}
    for n in range(4,8):
        for pat in sig:
            E=Counter()
            for p in permutations(range(1,n+1)):
                if next(occ(p,pat),None) is None: E[tuple(sorted(p[i] for i in range(n-1) if p[i]>p[i+1]))]+=1
            sig[pat].append(tuple(sorted(E.items())))
    cl={}
    for p,x in sig.items(): cl.setdefault(tuple(x),[]).append(''.join(map(str,p)))
    print('classes n<=7:',[c for c in cl.values() if len(c)>1])
