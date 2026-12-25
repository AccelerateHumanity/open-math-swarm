# G: A 2-closed in Phi+, increasing A-path x -> x s_beta (so x beta>0)  =>  beta in A ?
import sys,time;from cox import *
C=Cox(sys.argv[1]);lim=int(sys.argv[2]);S=list(C.closed()) if lim==0 else list({C.cl(sum(1<<i for i in random.sample(range(C.N),random.randint(2,2+C.n)))) for _ in range(lim)})
print(sys.argv[1],C.N,len(C.el),len(S))
ok=bad=0;first=None;t0=time.time()
for A in S:
    if time.time()-t0>500:break
    for x in range(len(C.el)):
        R=C.reach(A,x)
        for i,v in C.up[x]:
            if R[v]:
                if A>>i&1:ok+=1
                else:
                    bad+=1
                    if first is None or len(C.L if 0 else bin(A))<first[0]: first=(len(bin(A)),x,C.len[x],np.round(C.R[i],2),[tuple(np.round(C.R[k],2)) for k in range(C.N) if A>>k&1])
print(sys.argv[1],"ok",ok,"bad",bad,first)
