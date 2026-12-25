# log-concavity / unimodality of coordinate slices of type A_n cluster monomials, all initial triangulations
import sys,itertools,random,time
from math import comb
n=int(sys.argv[1]); mode=sys.argv[2]; maxm=int(sys.argv[3]); tl=float(sys.argv[4]) if len(sys.argv)>4 else 600
P=n+3
diags=[(i,j) for i in range(P) for j in range(i+2,P) if not(i==0 and j==P-1)]
cross=lambda a,b: a[0]<b[0]<a[1]<b[1] or b[0]<a[0]<b[1]<a[1]
def triangs(vs):
    if len(vs)<3: return [[]]
    r=[]
    a,b=vs[0],vs[-1]
    for k in range(1,len(vs)-1):
        for L in triangs(vs[:k+1]):
            for R in triangs(vs[k:]):
                t=L+R
                if k>1:t=t+[(a,vs[k])]
                if k<len(vs)-2:t=t+[(vs[k],b)]
                r.append(t)
    return r
T=[tuple(sorted(t)) for t in triangs(list(range(P)))]
def canon(t):
    best=None
    for r in range(P):
        for s in (1,-1):
            u=tuple(sorted(tuple(sorted(((s*a+r)%P,(s*b+r)%P))) for a,b in t))
            if best is None or u<best: best=u
    return best
reps=sorted(set(map(canon,T)))
def mul(p,q):
    r={}
    for a,c in p.items():
        for b,d in q.items():
            k=tuple(x+y for x,y in zip(a,b)); r[k]=r.get(k,0)+c*d
    return r
def add(p,q):
    r=dict(p)
    for k,c in q.items(): r[k]=r.get(k,0)+c
    return r
def expand(t):
    # expansions of all diagonals by Ptolemy: x_ab = (x_ac x_bd + x_ad x_bc)/x_cd for a triangulation edge cd crossed first
    idx={d:i for i,d in enumerate(t)}
    one={(0,)*n:1}; memo={}
    def edge(a,b):
        a,b=min(a,b),max(a,b)
        return (b-a==1 or (a,b)==(0,P-1))
    tri=set(t)
    def x(a,b):
        a,b=min(a,b),max(a,b)
        if edge(a,b): return one
        if (a,b) in tri:
            e=[0]*n; e[idx[(a,b)]]=1; return {tuple(e):1}
        if (a,b) in memo: return memo[(a,b)]
        # choose crossed diagonal opposite to a: triangle at a
        for (c,d) in t:
            if cross((a,b),(c,d)) :
                if ((a,c) in tri or (c,a) in tri or edge(a,c)) and ((a,d) in tri or (d,a) in tri or edge(a,d)):
                    r=add(mul(x(a,c),x(b,d)),mul(x(a,d),x(b,c)))
                    i=idx[(c,d)]
                    r={k[:i]+(k[i]-1,)+k[i+1:]:v for k,v in r.items()}
                    memo[(a,b)]=r; return r
        raise Exception
    return {d:x(*d) for d in diags}
def check(p):
    for i in range(n):
        for k,c in p.items():
            u=k[:i]+(k[i]+1,)+k[i+1:]; w=k[:i]+(k[i]-1,)+k[i+1:]
            cu=p.get(u,0); cw=p.get(w,0)
            if cu*cw>c*c: return ('LC',i,k,cw,c,cu)
        lines={}
        for k,c in p.items(): lines.setdefault(k[:i]+k[i+1:],[]).append(k[i])
        for l,v in lines.items():
            if max(v)-min(v)+1!=len(v): return ('GAP',i,l,sorted((e,p[l[:i]+(e,)+l[i:]]) for e in v))
    return None
t0=time.time();print(n,len(reps),'triangulation classes',flush=True); cnt=0; bad=0
if mode=='all':
  for t in reps:
    X=expand(t)
    for S in T:
        S=[d for d in S if d not in t]
        if not S: continue
        for m in itertools.product(range(maxm+1),repeat=len(S)):
            if sum(m)==0 or sum(m)>int(sys.argv[5]): continue
            p={(0,)*n:1}
            for d,e in zip(S,m):
                for _ in range(e): p=mul(p,X[d])
            cnt+=1; r=check(p)
            if r: print('BAD',t,S,m,r,flush=True); bad+=1
            if bad>8 or time.time()-t0>tl: print(cnt,'stopped');sys.exit()
else:
  random.seed(1); XX={t:expand(t) for t in reps}
  while time.time()-t0<tl:
    t=random.choice(reps);X=XX[t];S=[d for d in random.choice(T) if d not in t]
    p={(0,)*n:1};m=[]
    for d in S:
        e=random.choice([0,0,1,1,2,random.randint(0,maxm)]);m.append(e)
        for _ in range(e):
            p=mul(p,X[d]) if len(p)<4000 else p
            if len(p)>=4000: m[-1]='cut'
    cnt+=1; r=check(p)
    if r and 'cut' not in m: print('BAD',t,S,m,r,flush=True); bad+=1
    if bad>8: break
print('done',cnt,bad)
