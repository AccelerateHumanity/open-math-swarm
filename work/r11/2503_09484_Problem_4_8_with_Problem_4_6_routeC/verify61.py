"""The 61-vertex tree with two vertices of degree 4: path 0-1-...-55; u=12 has a leaf 58 and a leg 56-57;
w=25 has two leaves 59, 60.  For every integer partition of 61 a connected partition is written down explicitly
(a block label for every vertex) and then checked against the edge list only: block sizes, and
number of edges inside blocks = 61 - number of blocks (in a tree this holds iff all blocks are connected)."""
import sys
E=[(i,i+1) for i in range(55)]+[(12,56),(56,57),(12,58),(25,59),(25,60)]
deg=[0]*61
for a,b in E: deg[a]+=1;deg[b]+=1
assert len(E)==60 and sorted(i for i in range(61) if deg[i]==4)==[12,25] and max(deg)==4
LEGS=[[58],[57,56],list(range(12)),[59],[60],list(range(55,25,-1))]   # outer end first
MID=list(range(13,25))
def parts(n,m):
    if n==0: yield (); return
    for k in range(min(n,m),0,-1):
        for r in parts(n-k,k): yield (k,)+r
def find(lam):
    keys=sorted(set(lam),reverse=True); cnt=[lam.count(k) for k in keys]; seen=set(); cuts=[[] for _ in LEGS]
    def rec(i,left,cu,cw):
        if i==6:
            if sum(cnt)==1: return ('one',)
            for a,k in enumerate(keys):
                if cnt[a] and 0<=k-cu<=12:
                    cnt[a]-=1
                    for b,l in enumerate(keys):
                        if cnt[b] and l>=cw and k-cu+l-cw<=12:
                            cnt[b]-=1; m=[z for c,z in enumerate(keys) for _ in range(cnt[c])]; cnt[b]+=1; cnt[a]+=1
                            return ('two',k-cu,m)
                    cnt[a]+=1
            return None
        key=(i,left,cu,cw,tuple(cnt))
        if key in seen: return None
        seen.add(key)
        for a,k in enumerate(keys):
            if cnt[a] and k<=left:
                cnt[a]-=1; cuts[i].append(k); r=rec(i,left-k,cu,cw); cnt[a]+=1
                if r: return r
                cuts[i].pop()
        if i<3: cu+=left
        else: cw+=left
        return rec(i+1,len(LEGS[i+1]) if i<5 else 0,cu,cw)
    r=rec(0,1,1,1)
    if r is None: return None
    lab=[-1]*61; nb=2
    for leg,c in zip(LEGS,cuts):
        p=0
        for k in c:
            for v in leg[p:p+k]: lab[v]=nb
            p+=k; nb+=1
    for v in LEGS[0]+LEGS[1]+LEGS[2]+[12]:
        if lab[v]<0: lab[v]=0
    w=0 if r[0]=='one' else 1
    for v in LEGS[3]+LEGS[4]+LEGS[5]+[25]:
        if lab[v]<0: lab[v]=w
    if w==0:
        for v in MID: lab[v]=0
    else:
        p=r[1]
        for v in MID[:p]: lab[v]=0
        for k in r[2]:
            for v in MID[p:p+k]: lab[v]=nb
            p+=k; nb+=1
        for v in MID[p:]: lab[v]=1
    return lab
N=bad=0
for lam in parts(61,61):
    N+=1; lab=find(lam); good=False
    if lab:
        c={}
        for x in lab: c[x]=c.get(x,0)+1
        good=tuple(sorted(c.values(),reverse=True))==lam and sum(lab[a]==lab[b] for a,b in E)==61-len(lam)
    bad+=not good
print("partitions of 61:",N,"not realized:",bad)
