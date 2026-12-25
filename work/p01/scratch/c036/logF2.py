import sys; sys.argv=['x','none']
exec(open('sun.py').read().split('import sys')[0])
mp.dps=60
def T2(f,start,N,r,M,n):
    vals=[]
    for j in range(M):
        w=r*expjpi(mpf(2)*j/M); vals.append(log(fsum(f(k+w) for k in range(start,N))))
    return [fsum(v*expjpi(-mpf(2)*j*m/M) for j,v in enumerate(vals))/M/r**m for m in range(n+1)]
L8v=L8; L3v=L3
for n,N,extra in [('g2',260,[]),('g6',150,[L8v]),('g3',110,[L3v]),('g9',260,[G]),('g1',600,[L8v])]:
    f,s,r,ex=D[n]
    c=T2(f,0,N,mpf('0.04'),120,7)
    print(n, 'F0',nstr(exp(c[0]),20))
    for m in range(1,8):
        x=re(c[m])
        if abs(x)<1e-35: print('  ',m,'zero'); continue
        basis=[x,pi**m]+([zeta(m)] if m%2==1 and m>1 else [])+[e*pi**(m-2) for e in extra]
        print('  ',m,nstr(x,20),pslq(basis,maxcoeff=10**7,maxsteps=10**6),flush=True)
