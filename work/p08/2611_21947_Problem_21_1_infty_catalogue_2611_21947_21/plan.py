import math
N=9000
sv=[p>1 and all(p%q for q in range(2,int(p**.5)+1)) for p in range(N+1)]
H={}
for m in range(4,N+1,4):
    if sv[m-1] and (m-1)%4==3: H[m]=('p1',m-1)
    elif (m//2-1)%4==1 and sv[m//2-1]: H[m]=('p2',m//2-1)
    elif m in(52,92,100,116): H[m]=('w',m//4)
    elif m//2 in H or m==4: H[m]=('d',m//2)
H[1]=H[2]=0
if __name__=="__main__":
    ks=sorted(H)
    for m0 in ks:
        if m0<100 or m0>N/2: continue
        ch=[m0]
        while ch[-1]<2*m0:
            c=[m for m in ks if ch[-1]<m<=2*m0 and 20736*(m-ch[-1])<=289*ch[-1]]
            if not c: break
            ch.append(c[-1])
        if ch[-1]==2*m0: print(m0,len(ch),ch); break
