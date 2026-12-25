import flint, sys
N=int(sys.argv[1])
x=flint.fmpz_poly([0,1])
S0=flint.fmpz_poly([1]); S1=x
bad=[]
for n in range(1,N+1):
    # S1 is S_n
    f=S1.factor()
    if len(f[1])!=1 or f[1][0][1]!=1:
        bad.append(n); print("REDUCIBLE",n,[ (g.degree(),e) for g,e in f[1]],flush=True)
    if n%50==0: print("ok up to",n,flush=True)
    m=n
    S0,S1=S1,(x+2*m*(m+1))*S1-(m**4)*S0
print("done",N,"bad",bad)
