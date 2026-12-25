import sys,time
from core import *
for n in range(2,int(sys.argv[1])+1):
    for k in range(1,n+1):
        t=time.time(); M=Model(n,quotient(n,k)); s=M.enum()
        def ty(v,w):
            f=lambda a:'0' if abs(a)>k else '+-'[a<0]
            d=[i for i in range(n) if v[i]!=w[i]]
            p,q=d[0],d[-1]; return f(v[p])+f(v[q])
        print(n,k,'size',len(M.elts),'count',len(s),[sorted(set(ty(v,w) for v,w in x if not is_weak(n,v,w))) for x in s], [sum(not is_weak(n,v,w) for v,w in x) for x in s],round(time.time()-t,1),flush=True)
