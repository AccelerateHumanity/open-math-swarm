# m = 1 mod 3: recipes with either two reflections (block) or one doubled colour, after at most one reversal.
from recipes import *
def Miss(s0,s): return (s>s0 and (s-s0-2)%3==0) or (s<s0 and (s-s0-1)%3==0)
def Dcheck(inst,m,r):
    rev,(n,i)=r
    if rev is not None and rev not in inst: return False
    I=apply(inst,rev); s0=I[n][i]; s1=I[n][1-i]
    if not Miss(s0,s1): return False
    at={t:(k,j) for k,v in I.items() for j,t in enumerate(v)}
    for w in (s1-1,s1+1):
        if w%m not in at: return False
        k,j=at[w%m]
        if not Miss(s0,I[k][1-j]): return False
    return True
def run(cl,names,revs):
    cs=[('B',r) for r in cands(names) if r[0] in revs]+[('D',(rev,(n,i))) for rev in revs for n in names for i in (0,1)]
    res={}
    for k,insts in sorted(cl.items()):
        res[k]=[r for r in cs if all((check if r[0]=='B' else Dcheck)(i,m,r[1]) for i,m in insts)]
    S=set(res); 
    print("no recipe:",[k for k in S if not res[k]])
    S={k for k in S if res[k]}
    while S:
        cnt={}
        for k in S:
            for r in res[k]: cnt[r]=cnt.get(r,0)+1
        r=max(cnt,key=lambda r:(cnt[r],r[0]=='D',str(r))); cov={k for k in S if r in res[k]}; print(r,len(cov),sorted(cov)); S-=cov
def fam(A,withd,ms=(16,19,22)):
    cl={}
    for m in ms:
        for B in range(A+1,m):
            for C in range(A+1,m):
                if B==C: continue
                for E in (range(A+1,m) if withd else [None]):
                    if E in(B,C): continue
                    i={'a':(0,A),'b':(1,B),'c':(2,C)}
                    if withd: i['d']=(4 if A==3 else 3,E); 
                    o=[(B,'B'),(C,'C')]+([(E,'E')] if withd else [])
                    if withd and E<=i['d'][0]: continue
                    cl.setdefault((A%3,B%3,C%3)+((E%3,) if withd else ())+(order(*o),),[]).append((i,m))
    return cl
def merge(ds):
    o={}
    for d in ds:
        for k,v in d.items(): o.setdefault(k,[]).extend(v)
    return o
if __name__=="__main__":
    print("== A=3, abc, no rev"); run(fam(3,False),'abc',[None])
    print("== A=3, abc, rev"); run(fam(3,False),'abc',[None,'a','b','c'])
    print("== A=3, abcd, no rev"); run(fam(3,True),'abcd',[None])
    print("== A=3, abcd, rev"); run(fam(3,True),'abcd',[None,'a','b','c','d'])
    print("== A>=4, abc"); run(merge(fam(A,False) for A in range(4,15)),'abc',[None])
    print("== A>=4, abc rev"); run(merge(fam(A,False) for A in range(4,15)),'abc',[None,'a','b','c'])
    print("== A>=4, abcd rev"); run(merge(fam(A,True,(16,19)) for A in range(4,12)),'abcd',[None,'a','b','c','d'])
