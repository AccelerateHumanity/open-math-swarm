from recipes2 import *
import recipes2
def cover(cl,names,revs,D=True):
    cs=[('B',r) for r in cands(names) if r[0] in revs]+([('D',(rev,(n,i))) for rev in revs for n in names for i in (0,1)] if D else [])
    res={k:[r for r in cs if all((check if r[0]=='B' else Dcheck)(i,m,r[1]) for i,m in v)] for k,v in cl.items()}
    print("none:",len([k for k in res if not res[k]]),"of",len(res),sorted(k for k in res if not res[k]))
    S={k for k in res if res[k]}
    while S:
        cnt={}
        for k in S:
            for r in res[k]: cnt[r]=cnt.get(r,0)+1
        r=max(cnt,key=lambda r:(cnt[r],r[1][0] is None,str(r))); S0=S; S={k for k in S if r not in res[k]}; cov=S0-S
        proj=[sorted({k[j] for k in cov}) for j in range(5)]
        print(r,len(cov),proj if len(cov)==len(proj[0])*len(proj[1])*len(proj[2])*len(proj[3])*len(proj[4]) else sorted(cov)[:8])
if __name__=="__main__":
  cl=merge(fam(A,True,(16,19,22)) for A in range(4,14))
  print("no rev"); cover(cl,'abcd',[None],False)
  print("rev a"); cover(cl,'abcd',[None,'a'],False)
  print("rev all"); cover(cl,'abcd',[None,'a','b','c','d'],False)
