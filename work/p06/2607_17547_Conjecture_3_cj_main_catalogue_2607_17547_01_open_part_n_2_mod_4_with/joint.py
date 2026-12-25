import sys,itertools,json,fam,trans2
from trans2 import *
trans2.MS[:]=[0,1,2,20,21]
def joint(n0,ps,T=60):
    N=n0;mx=rowmax(n0,0);sp=specials(n0);m=cp_model.CpModel();X=[]
    for miss,(p,a) in enumerate(ps):
        al=cells(n0,0,0,p,a);mr=sp[miss][0]
        x={(r,c,s):m.NewBoolVar('') for (r,c),(d,s) in al.items() if (r,c)!=sp[miss] and d>=mx[r]-(r==mr)}
        for k in range(3):
            for i in range(N): m.AddExactlyOne(v for q,v in x.items() if q[k]==i)
        X.append(x)
    for q in X[0]:
        if q in X[1] and q in X[2]: m.AddBoolOr([x[q].Not() for x in X])   # conservative at m=0, sufficient? (checked later)
    s=cp_model.CpSolver();s.parameters.max_time_in_seconds=T;s.parameters.num_workers=2
    r=s.Solve(m)
    if r in(2,4): return [sorted((q[0],q[1]) for q,v in x.items() if s.Value(v)) for x in X]
    return s.StatusName(r)
CAND={28:[(('C','A','A'),(11,6,7),[[11],[13,12],[12]]),(('C','A','A'),(5,0,1),[[5],[7,6],[6]]),(('C','A','A'),(6,1,2),[[6],[8,7],[7]])],
30:[(('B','B','A'),(2,1,2),[[10],[9,8],[9,8]]),(('A','B','B'),(5,2,0),[[10,9],[8],[8]]),(('A','B','B'),(8,3,1),[[13,11],[11],[11]]),(('A','B','B'),(9,4,2),[[14,12],[12],[12]])]}
if __name__=='__main__':
    for n0 in(28,30):
        for nm,ws,P in CAND[n0]:
            fam.CFG[n0]=list(zip(nm,ws));fam.HEAD[n0]=fam.head(n0);done=False
            for ps in itertools.product(*P):
                r=joint(n0,[(p,a) for p,a in zip(ps,(0,1,0))]);print(n0,nm,ws,ps,r if isinstance(r,str) else 'OK',flush=True)
                if isinstance(r,list): print(r);done=True;break
            if done: break
