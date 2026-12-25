import sys; sys.argv=['x','none']
exec(open('sun.py').read().split('import sys')[0])
mp.dps=50
def T2(f,start,N,r,M,n):
    vals=[]
    for j in range(M):
        w=r*expjpi(mpf(2)*j/M); vals.append(log(fsum(f(k+w) for k in range(start,N))))
    return [fsum(v*expjpi(-mpf(2)*j*m/M) for j,v in enumerate(vals))/M/r**m for m in range(n+1)]
import sys
for n,N in [('g2',200),('g6',120),('g13',40),('g3',90),('g9',200),('g4',300)]:
    f,s,r,ex=D[n]
    c=T2(f,0,N,mpf('0.12'),96,8)
    print(n)
    for m in range(1,9):
        x=re(c[m]); y=im(c[m])
        basis=[x,pi**m]+([zeta(m)] if m>1 else [])+([log(2)**m] if 0 else [])
        rel=pslq(basis,maxcoeff=10**6,maxsteps=10**5) if abs(x)>1e-30 else 'zero'
        rel2=pslq([y,pi**m]+([zeta(m)] if m>1 else []),maxcoeff=10**6,maxsteps=10**5) if abs(y)>1e-25 else 'zero'
        print('  ',m,nstr(x,20),rel,'| im',nstr(y,10),rel2,flush=True)
