# guess P-recurrence for Q_k mod p, then exact; find singularities/exponents
exec(open('canon.py').read().split("def sfrac")[0].replace("N=int(sys.argv[1]); M=int(sys.argv[2])",""))
import sympy, itertools
K=110
q=[Q(k) for k in range(K)]
p=2**61-1
def null(rows,ncol):
    rows=[r[:] for r in rows]; piv=[];r=0
    for c in range(ncol):
        i=next((i for i in range(r,len(rows)) if rows[i][c]%p),None)
        if i is None: continue
        rows[r],rows[i]=rows[i],rows[r]; inv=pow(rows[r][c],-1,p); rows[r]=[x*inv%p for x in rows[r]]
        for i in range(len(rows)):
            if i!=r and rows[i][c]:
                f=rows[i][c]; rows[i]=[(x-f*y)%p for x,y in zip(rows[i],rows[r])]
        piv.append(c); r+=1
    return [c for c in range(ncol) if c not in piv],rows,piv
def rat(a):
    r0,r1,s0,s1=p,a%p,0,1
    while r1*r1*2>p: t=r0//r1; r0,r1=r1,r0-t*r1; s0,s1=s1,s0-t*s1
    return Fraction(r1,s1)
for tot in range(3,30):
  for R in range(1,8):
    D=tot-R
    if D<1 or (R+1)*(D+1)+8>K-R-1: continue
    rows=[[q[k+i]*k**j%p for i in range(R+1) for j in range(D+1)] for k in range(1,K-R)]
    fr,rw,pv=null(rows,(R+1)*(D+1))
    if fr:
        print("order",R,"deg",D,"dim",len(fr))
        c=fr[0]; v=[0]*((R+1)*(D+1)); v[c]=1
        for i,cc in enumerate(pv): v[cc]=-rw[i][c]%p
        # normalise by top coeff
        ld=v[-1] or 1; 
        v=[rat(x*pow(ld,-1,p)) for x in v]
        n=sympy.symbols('n')
        for i in range(R+1): print(i,sympy.factor(sum(sympy.Rational(v[i*(D+1)+j].numerator,v[i*(D+1)+j].denominator)*n**j for j in range(D+1))))
        raise SystemExit
print("none")
