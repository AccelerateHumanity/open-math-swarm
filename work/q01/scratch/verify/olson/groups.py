import math,sys
def groups(n,m=None):
    if n==1: yield []; return
    for d in range(2,n+1):
        if n%d==0 and (m is None or m%d==0):
            for g in groups(n//d,d): yield g+[d]
def isp(n):
    ps=[p for p in range(2,n+1) if n%p==0 and all(p%q for q in range(2,p))]; return len(ps)==1
tot=0;hard=[]
for n in range(2,129):
    kE=math.isqrt(2*n-1)+1
    assert (kE-1)**2<2*n<=kE**2
    for g in groups(n):
        tot+=1
        Ds=1+sum(d-1 for d in g); e=g[-1]
        if (isp(n) or len(g)<=2) and Ds<=kE: why='Dstar'
        elif e*(1+math.log(n/e))<kE: why='meshulam'
        else: why=None; hard.append((n,kE,g))
        if why and len(sys.argv)>1: print(n,g,kE,why)
if __name__=="__main__": print(tot,'groups', len(hard),'need search')
if __name__=="__main__":
  for h in hard: print(*h)
