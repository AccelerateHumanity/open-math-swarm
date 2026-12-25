"""N=5 flag algebra, structure = signs of dot (mode 1) or dot+cross (mode 3) of all pairs of difference vectors."""
import sys,itertools as I,numpy as np,subprocess,collections,pickle
fn,mode,out=sys.argv[1],int(sys.argv[2]),sys.argv[3];N=5
pairs={n:list(I.combinations(list(I.combinations(range(n),2)),2)) for n in (1,3,4,5)}
def sg(x):return 1 if x>0 else -1
class Cf:
    def __init__(s,P):
        s.D={};s.X={}
        V={(a,b):(P[b][0]-P[a][0],P[b][1]-P[a][1]) for a in range(5) for b in range(5) if a!=b}
        for u in V:
            for v in V:
                if set(u)!=set(v):
                    s.D[u,v]=sg(V[u][0]*V[v][0]+V[u][1]*V[v][1]);s.X[u,v]=sg(V[u][0]*V[v][1]-V[u][1]*V[v][0])
    def key(s,q,f=1):
        r=[s.D[(q[a],q[b]),(q[c],q[d])] for (a,b),(c,d) in pairs[len(q)]]
        if mode==3: r+=[f*s.X[(q[a],q[b]),(q[c],q[d])] for (a,b),(c,d) in pairs[len(q)]]
        return tuple(r)
fl=(1,-1) if mode==3 else (1,)
seen={}
rawseen=set();perms=list(I.permutations(range(5)))
for l in open(fn):
    a=list(map(int,l.split()))[1:];S=Cf(list(zip(a[::2],a[1::2])))
    k0=S.key(perms[0])
    if k0 in rawseen: continue
    orb={S.key(p,f) for p in perms for f in fl}
    rawseen|=orb;seen[min(orb)]=S
keys=sorted(seen);n=len(keys);print('classes',n,flush=True)
flags=collections.defaultdict(dict);rep={};C=[];d=[]
for gk in keys:
    S=seen[gk];c=collections.Counter()
    memo={}
    def fk(th,X,f):
        z=(th,X,f)
        if z not in memo: memo[z]=min(S.key(th+r,f) for r in I.permutations(X))
        return memo[z]
    na=0
    for t in I.combinations(range(5),3):
        a,b,e=t
        na+=S.D[(a,b),(a,e)]>0 and S.D[(b,a),(b,e)]>0 and S.D[(e,a),(e,b)]>0
    d.append(na/10)
    for f in fl:
        for th in I.permutations(range(5),3):
            tk=S.key(th,f);can=min(S.key(p,g) for p in I.permutations(th) for g in fl)
            if rep.setdefault((3,can),tk)!=tk: continue
            u,v=[x for x in range(5) if x not in th]
            F=flags[3,can];ids=[F.setdefault(fk(th,(x,),f),len(F)) for x in(u,v)]
            c[(3,can),min(ids),max(ids)]+=2/(120*len(fl))
        for th in range(5):
            rest=[x for x in range(5) if x!=th];F=flags[1,()]
            for A in I.combinations(rest,2):
                B=tuple(x for x in rest if x not in A)
                ids=[F.setdefault(fk((th,),X,f),len(F)) for X in(A,B)]
                c[(1,()),min(ids),max(ids)]+=1/(30*len(fl))
    C.append(c)
tl=list(flags);print('types',[(t[0],len(flags[t])) for t in tl],flush=True);nb=len(tl)
with open(out+'.dat-s','w') as f:
    f.write(f"{n}\n{nb+1}\n{' '.join(str(len(flags[t])) for t in tl)} -{n+1}\n{' '.join(map(str,d))}\n0 {nb+1} {n+1} {n+1} -1\n")
    for i,c in enumerate(C):
        for (t,a,b),v in c.items(): f.write(f"{i+1} {tl.index(t)+1} {a+1} {b+1} {-v/(1 if a==b else 2)!r}\n")
        f.write(f"{i+1} {nb+1} {i+1} {i+1} -1\n{i+1} {nb+1} {n+1} {n+1} 1\n")
pickle.dump((keys,C,dict(flags),tl,d),open(out+'.pkl','wb'))
print(subprocess.run(['csdp',out+'.dat-s',out+'.sol'],capture_output=True,text=True).stdout[-700:])
