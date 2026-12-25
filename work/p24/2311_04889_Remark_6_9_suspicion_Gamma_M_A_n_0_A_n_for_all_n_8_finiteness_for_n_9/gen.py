"""Turn the 16-step path found by cage.cpp into elementary moves on words in t_ab (a<b<=6), and re-verify it.
Moves: S i swap the commuting letters i,i+1; D i delete an equal pair; I i u insert u u; K i abcd s insert the
4-set relator (s=0) ab cd ac bd ad bc or its inverse (s=1).  Points are 0..5."""
import re,itertools as I,sys
PATH="""12 13 12 23
34 56 [12|34|56] 13 12 23
[15|26|34] [16|25|34] 13 12 23 56
[15|26|34] [16|25|34] 24 [13|24|56] 12 23
[15|26|34] [16|24|35] [16|25|34] [15|24|36] 12 23
[15|26|34] 16 [16|23|45] [15|24|36] 12 23
[15|26|34] 23 45 [15|24|36] 12 23
[15|26|34] 23 45 15 [15|23|46] [15|26|34] 12 23
[15|26|34] 45 46 [15|26|34] 12 23
26 [13|26|45] [14|26|35] 45 46 [15|26|34] 12 23
[14|26|35] 13 46 [15|26|34] 12 23
[14|26|35] 25 [13|25|46] [15|26|34] 12 23
[14|25|36] [14|26|35] [15|26|34] [16|25|34] 12 23
[14|25|36] [14|26|35] 12 34 [12|34|56] 23
[14|25|36] [14|26|35] 23 56
14 23 56 [14|23|56]
"""
words=[[(int(a)-1,int(b)-1) for a,b in re.findall(r'(\d)(\d)',l)] for l in PATH.splitlines()]+[[]]
com=lambda u,v:not set(u)&set(v)
def nf(w):
    r=[]
    for c in w:
        for i in range(len(r)-1,-1,-1):
            if r[i]==c: del r[i]; break
            if not com(r[i],c): r.append(c); break
        else: r.append(c)
    o=[]
    while r:
        b=min(i for i in range(len(r)) if 1 for _ in [0] if all(com(r[j],r[i]) for j in range(i)) and r[i]==min(r[k] for k in range(len(r)) if all(com(r[j],r[k]) for j in range(k))))
        o.append(r.pop(b))
    return o
rel={}
for a,b,c,d in I.combinations(range(6),4):
    r=[(a,b),(c,d),(a,c),(b,d),(a,d),(b,c)]
    rel[a,b,c,d,0]=r; rel[a,b,c,d,1]=r[::-1]
ops=[]
def ap(w,op):
    ops.append(op); k,i=op[:2]
    if k=='S': assert com(w[i],w[i+1]); return w[:i]+[w[i+1],w[i]]+w[i+2:]
    if k=='D': assert w[i]==w[i+1]; return w[:i]+w[i+2:]
    if k=='I': return w[:i]+[op[2]]*2+w[i:]
    if k=='K': return w[:i]+rel[op[2]]+w[i:]
def reduce(w):
    ch=True
    while ch:
        ch=False
        for i in range(len(w)):
            for j in range(i+1,len(w)):
                if w[i]==w[j]:
                    for k in range(j-1,i,-1): w=ap(w,('S',k))
                    w=ap(w,('D',i)); ch=True; break
                if not com(w[i],w[j]): break
            if ch: break
    return w
def arrange(w,t): # bubble w into t
    for i,c in enumerate(t):
        j=next(j for j in range(i,len(w)) if w[j]==c)
        for k in range(j-1,i-1,-1): w=ap(w,('S',k))
    assert w==t; return w
def ideals(w): # linear extensions prefixes
    seen={}; st=[()]
    while st:
        s=st.pop()
        if s in seen: continue
        seen[s]=1
        for i in range(len(w)):
            if i not in s and all(j in s or com(w[j],w[i]) for j in range(i)): st.append(tuple(sorted(s+(i,))))
    return seen
# composite relator X Y X Y for two of the three commuting pairs (inserted as two K moves)
blk={}
for a,b,c,d in I.combinations(range(6),4):
    P=[[(a,b),(c,d)],[(a,c),(b,d)],[(a,d),(b,c)]]
    for x,y in ((0,1),(1,2),(0,2)): blk[a,b,c,d,x,y]=(P[x]+P[y])*2
allrel={**rel,**blk}
def moves(cur,cap):
    for s in ideals(cur):
        g=[cur[i] for i in s]; rest=[cur[i] for i in range(len(cur)) if i not in s]
        for key,r in allrel.items():
            for e in range(0,len(r),2):
                z=nf(g+r[e:]+r[:e]+rest)
                if len(z)<=cap: yield z,(g,r[:e][::-1],rest,key)
def path(cur,T):
    for slack in (0,2,4):
        cap=max(len(cur),len(T))+slack
        par={tuple(cur):None}; Q=[cur]
        for x in Q:
            if len(par)>3000: break
            for z,m in moves(x,cap):
                if tuple(z) not in par:
                    par[tuple(z)]=(x,m)
                    if z==T:
                        o=[]
                        while par[tuple(z)]: x,m=par[tuple(z)]; o.append((m,z)); z=x
                        return o[::-1]
                    Q.append(z)
    raise Exception("no path",cur,T)
def insK(cur,p,key):
    if len(key)==5: return ap(cur,('K',p,key))
    a,b,c,d,x,y=key; tgt=nf(cur[:p]+blk[key]+cur[p:])
    # X Y X Y = (X Y Z)(Z X Y) up to commuting; Z X Y is a conjugate of the standard relator or its inverse
    P=[[(a,b),(c,d)],[(a,c),(b,d)],[(a,d),(b,c)]]; Z=P[3-x-y]; k0=(a,b,c,d,0)
    if (x,y)==(0,1):                       # ABC . C(ABC)C
        cur=ap(cur,('K',p,k0)); q=p+6; g=Z
    elif (x,y)==(1,2):                     # A(ABC)A . ABC
        cur=ap(cur,('K',p,k0)); q=p; g=Z
    else:                                  # ACAC = B-conjugates of the inverse CBA
        k1=(a,b,c,d,1); B=P[1]
        # A C B = A(CBA)A ;  B A C = (CBA) conjugated by B A
        A=P[0]
        def conj(cur,q,g):
            for n,c_ in enumerate(g): cur=ap(cur,('I',q+n,c_))
            return ap(cur,('K',q+len(g),k1))
        cur=conj(cur,p,A); cur=conj(cur,p+10,B+A)
        cur=reduce(cur); assert nf(cur)==tgt; return cur
    for n,c_ in enumerate(g): cur=ap(cur,('I',q+n,c_))
    cur=ap(cur,('K',q+len(g),k0)); cur=reduce(cur); assert nf(cur)==tgt; return cur
cur=words[0]
for t in words[1:]:
    cur=reduce(cur); T=nf(t); cur=arrange(cur,nf(cur))
    if cur==T: continue
    pth=path(cur,T); print(len(pth),len(T),file=sys.stderr,flush=True)
    for (g,ex,rest,key),z in pth:
        cur=arrange(cur,g+rest); p=len(g)
        for q,c in enumerate(ex): cur=ap(cur,('I',p+q,c))
        cur=reduce(insK(cur,p+len(ex),key)); cur=arrange(cur,nf(cur)); assert cur==z
assert cur==[]
w=words[0]; n=len(ops); L=list(ops); mx=0
for o in L: w=ap(w,o); mx=max(mx,len(w))
assert w==[]
print(n,"moves; K moves",sum(o[0]=='K' for o in L),"max length",mx,file=sys.stderr)
def f(o):
    k,i=o[:2]
    if k=='S': return f".s {i}"
    if k=='D': return f".d {i}"
    if k=='I': return f".i {i} {o[2][0]} {o[2][1]}"
    a,b,c,d,s=o[2]; return f".k {i} {a} {b} {c} {d} {'true' if s else 'false'}"
print("["+", ".join(map(f,L))+"]")
