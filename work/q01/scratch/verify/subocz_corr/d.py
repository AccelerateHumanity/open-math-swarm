import subprocess,sys,math,itertools,time
from concurrent.futures import ThreadPoolExecutor
def parts(e,m=None):
    if e==0: yield []; return
    for a in range(min(e,m or e),0,-1):
        for p in parts(e-a,a): yield [a]+p
def groups(n):  # via primary decomposition, then invariant factors (independent of divisor-chain recursion)
    f={};q=n;p=2
    while q>1:
        while q%p==0: f[p]=f.get(p,0)+1;q//=p
        p+=1
    for ch in itertools.product(*[[(p,x) for x in parts(e)] for p,e in f.items()]):
        L=max(len(x) for _,x in ch); d=[1]*L
        for p,x in ch:
            for i,a in enumerate(x): d[i]*=p**a
        yield d   # d[0] largest
def run(k,g):
    t=time.time();o=subprocess.run(['./s',str(k)]+[str(x) for x in g],capture_output=True,text=True,check=True).stdout.strip()
    print(g,k,o,'%.1fs'%(time.time()-t),flush=True)
    if o.startswith('FOUND'):
        els=list(map(int,o.split(':')[1].split())); assert len(set(els))==k
        def vec(x):
            v=[]
            for m in g: v.append(x%m); x//=m
            return tuple(v)
        S=set()
        for e in map(vec,els): S|={tuple((a+b)%m for a,b,m in zip(s,e,g)) for s in S}|{e}
        assert (0,)*len(g) not in S
        return True
    assert o.startswith('none'); return False
def one(n):
    k=next(k for k in range(n+2) if k*k>=2*n); G=list(groups(n)); assert [n] in G
    er=not any([run(k,g) for g in G]); j=k-1
    while not run(j,[n]): j-=1
    sub=er if j+1==k else not any([run(j+1,g) for g in G if g!=[n]])
    print('SUM',n,len(G),k,'erdos',er,'OlC',j+1,'subocz',sub,flush=True)
if __name__=='__main__':
    with ThreadPoolExecutor(int(sys.argv[3])) as ex: list(ex.map(one,range(int(sys.argv[1]),int(sys.argv[2])+1)))
