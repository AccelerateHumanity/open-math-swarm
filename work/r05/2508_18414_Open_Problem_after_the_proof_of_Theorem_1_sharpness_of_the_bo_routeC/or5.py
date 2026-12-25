# N=5 flags for patterns WITH order type. element per ordered triple: (vertex or -1, orientation sign)
from enum_lp import *
import collections
n=5;T=list(itertools.combinations(range(5),3));ix={t:a for a,t in enumerate(T)}
S=[]
for c in order_types(5,3):
    for p in patterns(5,c): S.append({t:(p[a],1 if c[a] else -1) for a,t in enumerate(T)})
def key(s,seq):
    pos={v:i for i,v in enumerate(seq)};pos[-1]=-1;out=[]
    for a,b,c in itertools.combinations(seq,3):
        t=tuple(sorted((a,b,c)));v,o=s[t]
        if ((a>b)+(a>c)+(b>c))%2:o=-o
        out.append(pos[v]*2+(o>0))
    return tuple(out)
def mir(s): return {t:(v,-o) for t,(v,o) in s.items()}
P5=list(itertools.permutations(range(5)))
cl={}
for s in S:
    k=min(key(s,p) for p in P5)
    if k not in cl: cl[k]=s; m=mir(s); cl.setdefault(min(key(m,p) for p in P5),m)
H=list(cl.values()); print('oriented classes',len(H),flush=True)
blocks={};rows=[]
for s in H:
    cnt=collections.Counter()
    for v in range(5):
        fl=blocks.setdefault('v',{}); rest=[x for x in range(5) if x!=v]
        for A in itertools.combinations(rest,2):
            B=[x for x in rest if x not in A]; f=lambda A:min(key(s,(v,)+q) for q in itertools.permutations(A))
            a=fl.setdefault(f(A),len(fl));b=fl.setdefault(f(B),len(fl)); cnt['v',a,b]+=.5;cnt['v',b,a]+=.5
    for R in itertools.combinations(range(5),3):
        ks=[(key(s,p),p) for p in itertools.permutations(R)]; t=min(ks)[0]; rs=[p for k,p in ks if k==t]; fl=blocks.setdefault(t,{})
        a_,b_=[x for x in range(5) if x not in R]
        for p in rs:
            a=fl.setdefault(key(s,p+(a_,)),len(fl));b=fl.setdefault(key(s,p+(b_,)),len(fl)); cnt[t,a,b]+=.5/len(rs);cnt[t,b,a]+=.5/len(rs)
    rows.append(cnt)
ks=list(blocks);print({k:len(blocks[k]) for k in ks});kn={k:i+1 for i,k in enumerate(ks)};K=len(H);nb=len(ks)+1
with open('/root/lab/tmp/o5.dat-s','w') as f:
    f.write(f"{K}\n{nb}\n{' '.join(str(len(blocks[k])) for k in ks)} -{K+2}\n"+' '.join(repr(sum(v>=0 for v,o in s.values())/10) for s in H)+f"\n0 {nb} {K+1} {K+1} 1.0\n0 {nb} {K+2} {K+2} -1.0\n")
    for i,c in enumerate(rows):
        for (k,a,b),w in c.items():
            if a<=b: f.write(f"{i+1} {kn[k]} {a+1} {b+1} {w*.3!r}\n")
        f.write(f"{i+1} {nb} {i+1} {i+1} 1.0\n{i+1} {nb} {K+1} {K+1} 1.0\n{i+1} {nb} {K+2} {K+2} -1.0\n")
