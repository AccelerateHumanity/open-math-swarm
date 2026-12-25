# gadget: points (a,z), a in 1..2m, z in {0,1}^C. coords 0..C; coord0 parity = a, coord c parity = z_c (1->odd)
# sizes L[0..C] (even path lengths). |a-b|<=1 => adjacent in some coord. ends a=1,2m => some coord at an end (1 or L).
import sys,itertools,time,threading
from pysat.solvers import Cadical153, Glucose4
def solve(m,L,want=False,tl=60):
    C=len(L)-1; Z=list(itertools.product((0,1),repeat=C)); n=[0]
    def new(): n[0]+=1; return n[0]
    X={}; cl=[]
    for a in range(1,2*m+1):
        for z in Z:
            for c in range(C+1):
                par=a%2 if c==0 else z[c-1]
                ps=[p for p in range(1,L[c]+1) if p%2==par]
                for p in ps: X[a,z,c,p]=new()
                vs=[X[a,z,c,p] for p in ps]; cl.append(vs)
                for i in range(len(vs)):
                    for j in range(i): cl.append([-vs[i],-vs[j]])
    pts=[(a,z) for a in range(1,2*m+1) for z in Z]
    for i,(a,z) in enumerate(pts):
        for (b,w) in pts[i+1:]:
            if b-a>1: break
            big=[]
            for c in range(C+1):
                if (a%2!=b%2) if c==0 else z[c-1]!=w[c-1]:
                    e=new(); big.append(e)
                    for p in range(1,L[c]+1):
                        if (a,z,c,p) in X:
                            cl.append([-e,-X[a,z,c,p]]+[X[b,w,c,q] for q in(p-1,p+1) if (b,w,c,q) in X])
                        if (b,w,c,p) in X:
                            cl.append([-e,-X[b,w,c,p]]+[X[a,z,c,q] for q in(p-1,p+1) if (a,z,c,q) in X])
            cl.append(big)
    for a in(1,2*m):
        for z in Z: cl.append([X[a,z,c,p] for c in range(C+1) for p in(1,L[c]) if (a,z,c,p) in X])
    s=Glucose4(bootstrap_with=cl); t=threading.Timer(tl,s.interrupt); t.start()
    r=s.solve_limited(expect_interrupt=True); t.cancel()
    if r and want:
        M=set(v for v in s.get_model() if v>0)
        return {(a,z):tuple(next(p for p in range(1,L[c]+1) if X.get((a,z,c,p)) in M) for c in range(C+1)) for a,z in pts}
    return r
if __name__=="__main__":
    C=int(sys.argv[1]); tl=int(sys.argv[2])
    for m in range(1,int(sys.argv[3])+1):
        for d in range(0,m+3):
            t=time.time(); r=solve(m,[2*(m+d)]*(C+1),tl=tl); print("C",C,"m",m,"all M=",m+d,r,round(time.time()-t,1),flush=True)
            if not r: break
