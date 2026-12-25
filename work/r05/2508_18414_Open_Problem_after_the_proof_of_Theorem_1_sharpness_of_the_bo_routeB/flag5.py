"""Flag algebra N=5 on 'apex structures' (each triple: 0=acute, or 1+vertex of the obtuse angle).
usage: flag5.py pointsfile mode ; mode in plain|apex|orient (orient adds orientation sign up to reflection)"""
import sys,itertools as I,numpy as np,subprocess,collections,os
from fractions import Fraction
fn,mode=sys.argv[1],sys.argv[2]; N=5; OUT='/root/lab/tmp/B5_'+mode
def struct(P):
    n=len(P);S={}
    for t in I.combinations(range(n),3):
        v=-1
        for k in range(3):
            a,b,c=P[t[k]],P[t[k-1]],P[t[k-2]]
            if (b[0]-a[0])*(c[0]-a[0])+(b[1]-a[1])*(c[1]-a[1])<0:v=t[k]
        a,b,c=[P[i] for i in t]; o=(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
        S[t]=(v if mode!='plain' else (0 if v>=0 else -1), (1 if o>0 else -1) if mode=='orient' else 0)
    return S
def key(S,seq):
    """structure restricted to labelled sequence, relabelled 0..; tuple"""
    pos={v:i for i,v in enumerate(seq)};out=[]
    for a,b,c in I.combinations(seq,3):
        t=tuple(sorted((a,b,c)));v,o=S[t]
        if o and ((a>b)+(a>c)+(b>c))%2:o=-o
        out.append((pos[v] if (mode!='plain' and v>=0) else v,o))
    return tuple(out)
flip=lambda k:tuple((v,-o) for v,o in k)
def canon(S,vs): return min(min(k,flip(k)) for k in (key(S,p) for p in I.permutations(vs)))
def flagcanon(S,th,rest): return min(key(S,th+r) for r in I.permutations(rest))
G={}
for l in open(fn):
    a=list(map(int,l.split()))[1:];S=struct(list(zip(a[::2],a[1::2])))
    vs=range(N)
    if mode=='orient':
        G.setdefault(canon(S,vs),S)
    else: G.setdefault(canon(S,vs),S)
keys=sorted(G);print('classes',len(keys),flush=True)
def norm(k):return min(k,flip(k)) if mode=='orient' else k
types={};  # (k, canonical type key)-> list flags
rows=[]
# choose one labelling per type orbit
rep={}
flags=collections.defaultdict(dict);C=[]
for gk in keys:
    S=G[gk];c=collections.Counter()
    for S in ([S,{t:(v,-o) for t,(v,o) in S.items()}] if mode=='orient' else [S,S]):
      for k in (1,3):
          m=(N-k)//2
          for th in I.permutations(range(N),k):
              tk=key(S,th)
              can=min(min(key(S,p),flip(key(S,p))) for p in I.permutations(th)) if k==3 else ()
              r=rep.setdefault((k,can),tk)
              if tk!=r: continue
              fl=False
              rest=[v for v in range(N) if v not in th]
              for A in I.combinations(rest,m):
                  B=tuple(v for v in rest if v not in A)
                  f=[]
                  for X in(A,B):
                      q=[key(S,th+r2) for r2 in I.permutations(X)]
                      f.append(min(map(flip,q)) if fl else min(q))
                  ids=[flags[(k,can)].setdefault(x,len(flags[(k,can)])) for x in f]
                  c[((k,can),min(ids),max(ids))]+=1
    C.append(c)
tl=list(flags);print('types',[(t[0],len(flags[t])) for t in tl])
d=[Fraction(sum(1 for t in I.combinations(range(N),3) if G[g][t][0]<0),10) for g in keys]
nb=len(tl);n=len(keys)
with open(OUT+'.dat-s','w') as f:
    f.write(f"{n}\n{nb+1}\n{' '.join(str(len(flags[t])) for t in tl)} -{n+1}\n{' '.join(str(float(x)) for x in d)}\n")
    f.write(f"0 {nb+1} {n+1} {n+1} -1\n")
    for i,c in enumerate(C):
        for (t,a,b),v in c.items():
            tot=2*{1:5*6,3:60*2}[t[0]]
            f.write(f"{i+1} {tl.index(t)+1} {a+1} {b+1} {-(v/tot)/(1 if a==b else 2)!r}\n")
        f.write(f"{i+1} {nb+1} {i+1} {i+1} -1\n{i+1} {nb+1} {n+1} {n+1} 1\n")
import pickle;pickle.dump((keys,[dict(c) for c in C],dict(flags),tl,d,G),open(OUT+'.pkl','wb'))
print(subprocess.run(['csdp',OUT+'.dat-s',OUT+'.sol'],capture_output=True,text=True).stdout[-900:])
