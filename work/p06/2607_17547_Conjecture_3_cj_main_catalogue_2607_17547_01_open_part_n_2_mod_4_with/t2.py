from trans import *
import json
res={}
for n0 in(28,30):
    for miss in range(3):
        for p1 in range(0,n0//2+1):
            for a in(0,1):
                t=solve(n0,p1,p1+n0//2,a,miss,20)
                if isinstance(t,list): res.setdefault(str((n0,miss)),[]).append((p1,a,t))
                elif t=='UNKNOWN': print(n0,miss,p1,a,'?')
        print(n0,miss,[(p,a) for p,a,_ in res.get(str((n0,miss)),[])],flush=True)
json.dump(res,open('t2.json','w'))
