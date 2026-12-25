# General recipes: optional reversal, set Z of doubled visits, optional reflected block [p,q); checked by the true local condition.
import itertools,sys
from recipes import order,apply
from recipes2 import fam,merge
def okcol(I,m,Z,blk):
    st=[1]*m
    if blk:
        p,q=blk
        if not(0<=p<m and 0<=q<m) or p==q: return False
        p,q=min(p,q),max(p,q)
        for t in range(p+1,q+1): st[t]=-1     # steps at times p+1..q : between edge t-1 and t
    for z in Z: st[z]=0
    if sum(st)%3: return False
    c=[0]*m
    for t in range(1,m): c[t]=(c[t-1]+st[t])%3
    at={t:k for k,v in I.items() for t in v}
    for t in range(m):
        t2=(t+1)%m; pr=c[t-1]; nx=c[t2]; a=at.get(t); b=at.get(t2)
        if pr!=nx and a is None and b is None: continue
        pc=[0,0,0]; pc[pr]+=1; pc[nx]+=1
        for k in {a,b}-{None}:
            for s in I[k]:
                if s!=t and s!=t2:
                    for i in range(3): pc[i]-=1
                    pc[c[s-1]]+=1; pc[c[s]]+=1
        if max(pc)>1: return False
    return True
def run(cl,names,revs,zs=(0,1,2),blks=True):
    vis=[(n,i) for n in names for i in(0,1)]
    ed=[(n,i,o) for n,i in vis for o in(0,-1)]
    cs=[(rev,Z,b) for z in zs for b in ([None]+(list(itertools.combinations(ed,2)) if blks else [])) for rev in revs for Z in itertools.combinations(vis,z)]
    res={}
    def ck(r,i,m):
        rev,Z,b=r; I=apply(i,rev)
        return okcol(I,m,[I[n][k] for n,k in Z],b and tuple((I[n][k]+o) for n,k,o in b))
    for k,insts in sorted(cl.items()): 
        L=[]
        for r in cs:
            if all(ck(r,i,m) for i,m in insts): L.append(r)
        res[k]=L
    print("no recipe:",[k for k in res if not res[k]]); S={k for k in res if res[k]}
    while S:
        cnt={}
        for k in S:
            for r in res[k]: cnt[r]=cnt.get(r,0)+1
        r=max(cnt,key=lambda r:(cnt[r],-len(r[1]),str(r))); cov={k for k in S if r in res[k]}; print(r,len(cov),sorted(cov)); S-=cov
    sys.stdout.flush(); return res
if __name__=="__main__":
    ms=(16,19)
    print("A=3 abc norev"); run(fam(3,False,ms),'abc',[None])
    print("A=3 abc rev z<=1"); run(fam(3,False,ms),'abc',[None,'a','b','c'],(0,1))
