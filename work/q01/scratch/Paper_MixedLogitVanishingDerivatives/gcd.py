import flint, sys
N=int(sys.argv[1])
X=flint.fmpz_poly([0,1]); one=flint.fmpz_poly([1])
P=[X]
for n in range(1,N+1):
    P.append(X*(one-X)*P[-1].derivative())
base=X*(one-X)*(one-2*X)
bad=[]
for m in range(1,N+1):
    for n in range(m+1,N+1):
        g=flint.fmpq_poly(P[m]).gcd(flint.fmpq_poly(P[n]))
        if flint.fmpq_poly(base) % g != 0: bad.append((m,n,g))
print("N",N,"bad",bad[:5],len(bad))
# irreducibility of reduced factor
red=[]
for n in range(1,N+1):
    f=P[n]
    c,fs=f.factor()
    nontriv=[(p,e) for p,e in fs if p.degree()>1]
    if len(nontriv)>1 or any(e>1 for p,e in nontriv): red.append(n)
print("n with reducible core:",red)
