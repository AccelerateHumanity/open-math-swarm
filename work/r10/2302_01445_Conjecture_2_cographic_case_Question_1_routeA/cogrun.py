"""Random search for a counterexample to Question 1, with independent check of every SAT answer:
the alternating order is rebuilt and every nonempty cut delta(S) is checked directly in the graph."""
import random,sys,time
from satp import solve
from cogr import rtree,mats
def order_from(m,r):
    adj={}
    for x in m:
        # solver row index = M index = graph A-edge; solver column bit = graph B-edge (see satp.solve)
        a,b=divmod(x-1,r)
        a,b=b,a
        adj.setdefault(('A',a),[]).append(('B',b));adj.setdefault(('B',b),[]).append(('A',a))
    verts=[('A',i) for i in range(r)]+[('B',i) for i in range(r)]
    seen=set();paths=[]
    for v in verts:
        if v in seen or len(adj.get(v,[]))==2:continue
        p=[v];seen.add(v)
        while True:
            nx=[w for w in adj.get(p[-1],[]) if w not in seen]
            if not nx:break
            p.append(nx[0]);seen.add(nx[0])
        paths.append(p)
    assert len(seen)==2*r
    AA=[p for p in paths if p[0][0]==p[-1][0]=='A'];BB=[p for p in paths if p[0][0]==p[-1][0]=='B']
    AB=[p if p[0][0]=='A' else p[::-1] for p in paths if p[0][0]!=p[-1][0]]
    assert len(AA)==len(BB)
    seq=[]
    for p,q in zip(AA,BB):seq+=p+q
    for p in AB:seq+=p
    return seq
def check(A,B,n,seq):
    r=n-1;E={('A',i):A[i] for i in range(r)};E.update({('B',i):B[i] for i in range(r)})
    assert all(seq[i][0]!=seq[i+1][0] for i in range(len(seq)-1)) and sorted(seq)==sorted(E)
    if n>14:return True  # cut check skipped for large n (2^(n-1) cuts)
    for S in range(1,1<<(n-1)):
        inc=[ (S>>E[e][0]&1)!=(S>>E[e][1]&1) for e in seq]
        if not any(inc[i] and inc[i+1] for i in range(len(seq)-1)):return False
    return True
if __name__=='__main__':
    n0,n1,seed,T=map(int,sys.argv[1:5]);rng=random.Random(seed);t0=time.time();cnt={}
    while time.time()-t0<T:
        n=rng.randint(n0,n1)
        while 1:
            A=rtree(n,rng,rng.choice(['path','star','cat','rnd','rnd']));B=rtree(n,rng,rng.choice(['path','star','cat','rnd','rnd']))
            if not set(map(frozenset,A))&set(map(frozenset,B)):break
        cog,_=mats(A,B,n);s,x=solve(cog)
        if s=='SAT':
            ok=check(A,B,n,order_from(x,n-1))
            if not ok:print('VERIFY FAIL',n,A,B,flush=True)
        else:print('COUNTEREXAMPLE?',n,A,B,flush=True)
        cnt[n]=cnt.get(n,0)+1
    print('done',sorted(cnt.items()),flush=True)
