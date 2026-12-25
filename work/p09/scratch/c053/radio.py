import sys,time
from pysat.solvers import Cadical153
from pysat.card import CardEnc
def build(k,m,H,N,cyc):
    d=k+1; v=lambda c,l:c*H+l+1; top=N*H; cl=[]
    for c in range(N):
        for l in range(H):
            for t in range(0,d):
                if cyc:
                    if t>N//2: break
                    c2=(c+t)%N
                else:
                    c2=c+t
                    if c2>=N: break
                r=d-1-t
                for l2 in range(max(0,l-r),min(H,l+r+1)):
                    a,b=v(c,l),v(c2,l2)
                    if a!=b: cl.append((-a,-b))
        lits=[v(c,l) for l in range(H)]
        if m==1: cl.append(tuple(lits))
        else:
            e=CardEnc.atleast(lits,m,top_id=top,encoding=1); top=max(top,e.nv); cl+=[tuple(x) for x in e.clauses]
    return cl
def solve(k,m,H,N,cyc,tl=60):
    from threading import Timer
    import multiprocessing as mp
    def w(q):
        s=Cadical153(bootstrap_with=build(k,m,H,N,cyc)); r=s.solve()
        q.put([ [x-1-c*H for x in s.get_model()[c*H:(c+1)*H] if x>0] for c in range(N)] if r else False)
    q=mp.Queue(); p=mp.Process(target=w,args=(q,)); p.start()
    try: r=q.get(timeout=tl)
    except Exception: r=None
    p.terminate(); p.join(); return r
if __name__=="__main__":
    k,m=int(sys.argv[1]),int(sys.argv[2]); tl=float(sys.argv[3])
    conj=((k+1)**2+1)//2*m
    H=conj-1
    pmax=int(sys.argv[4])
    for p in range(k+1,pmax+1):
        t=time.time(); r=solve(k,m,H,p,True,tl)
        print(k,m,'conj H',conj,'try H',H,'period',p,'SAT' if r else r,round(time.time()-t,1),r if r else '',flush=True)
        if r: break
