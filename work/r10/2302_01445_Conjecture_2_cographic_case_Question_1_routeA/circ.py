# double circulant [I|circ(c)] sweep with per-instance time limit
import sys,time,multiprocessing as mp
from satp import *
def rot(c,k,r):return ((c<<k)|(c>>(r-k)))&((1<<r)-1)
def M_of(c,r):return [rot(c,k,r) for k in range(r)]
def job(a):
    M,n=a
    t=time.time();s,x=solve(M);return s,round(time.time()-t,2)
def lim(M,T):
    q=mp.Queue()
    p=mp.Process(target=lambda:q.put(job((M,0))));p.start()
    try:r=q.get(timeout=T)
    except Exception:r=('LIMIT',T)
    p.kill();p.join();return r
if __name__=='__main__':
    r=int(sys.argv[1]);T=float(sys.argv[2]);seen=set();res=[]
    import math
    for c in range(1,1<<r):
        k=min(sum(1<<((i*u+s)%r) for i in range(r) if c>>i&1) for u in range(1,r) if math.gcd(u,r)==1 for s in range(r))
        if k in seen:continue
        seen.add(k);M=M_of(c,r)
        if not inv(M):continue
        s=lim(M,T);res.append((s[1],s[0],bin(c)))
        if s[0]!='SAT':print(r,s,bin(c),flush=True)
    res.sort();print(r,len(res),'hardest',res[-5:],flush=True)
