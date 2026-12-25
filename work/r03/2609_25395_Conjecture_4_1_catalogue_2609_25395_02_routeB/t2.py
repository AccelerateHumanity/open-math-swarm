import sys;from cox import *
C=Cox(sys.argv[1]);lim=int(sys.argv[2]);S=list(C.closed()) if lim==0 else list({C.cl(sum(1<<i for i in random.sample(range(C.N),random.randint(2,2+C.n)))) for _ in range(lim)})
print(sys.argv[1],C.N,len(C.el),len(S))
st=defaultdict(lambda:[0,0]);T=set(C.tid);ex={}
for A in S:
    RA=C.reach(A)
    for s in range(C.n):
        inA=A>>s&1; A0=A&~(1<<s); R2=C.reach(C.conj(A0,s)); 
        for y in range(len(C.el)):
            if RA[y]:
                ys=C.rm[y][s]; sy=C.lm[y][s]
                dl=C.len[sy]<C.len[y];dr=C.len[ys]<C.len[y]
                z=[RA[ys],R2[ys]]
                k=(inA,dl,dr,ys in T);r=bool(z[0] or z[1]);st[k][r]+=1
                if not r and (k not in ex or C.len[y]<ex[k][0]): ex[k]=(C.len[y],y,s,[tuple(np.round(C.R[i],2)) for i in range(C.N) if A>>i&1])
for k in sorted(st): print(k,"C no/yes",st[k],ex.get(k) if k[0] and k[2] else "")
