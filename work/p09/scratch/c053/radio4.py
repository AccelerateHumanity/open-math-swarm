from radio import *
for k,m in [(2,1),(2,2),(2,3),(3,1),(3,2),(3,3),(4,1),(4,2),(5,1),(6,1),(7,1)]:
    conj=((k+1)**2+1)//2*m
    a='' 
    for n in range(2*k+1,2*k+1+(40 if m<3 else 30)):
        r0=solve(k,m,conj,n,True,12); r1=1 if r0 else solve(k,m,conj+1,n,True,12)
        a+= '=' if r0 else '+' if r1 else ('X' if r1 is False else '?')
    print(k,m,'from n=',2*k+1,a,flush=True)
