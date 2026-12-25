import numpy as np,itertools,math,json
def solve(m):
    h=(m-1)//2
    bits=((np.arange(2**h)[:,None]>>np.arange(h))&1)*2-1
    S=np.ones((2**h,m),int); 
    for i in range(h): S[:,i+1]=bits[:,i]; S[:,m-1-i]=bits[:,i]
    F=np.fft.fft(S,axis=1).real; P=np.rint(np.fft.ifft(F**2,axis=1).real).astype(int)[:,1:h+1]
    ok=(F**2).max(1)<=4*m+1e-6; S=S[ok];P=P[ok]; sm=S.sum(1)
    rng=np.random.default_rng(0); w=rng.integers(1,2**40,h)
    key=P@w; 
    cl={abs(s):np.where(np.abs(sm)==s)[0] for s in set(np.abs(sm))}
    ss=sorted(cl)
    for q in itertools.combinations_with_replacement(ss,4):
        if sum(x*x for x in q)!=4*m: continue
        a,b,c,d=[cl[x] for x in q]
        A=(key[a][:,None]+key[b][None]).ravel(); B=-(key[c][:,None]+key[d][None]).ravel()
        o=np.intersect1d(A,B)
        if len(o):
            i=np.where(A==o[0])[0][0]; j=np.where(B==o[0])[0][0]
            r=[S[a[i//len(b)]],S[b[i%len(b)]],S[c[j//len(d)]],S[d[j%len(d)]]]
            for s in range(1,m): assert sum((x*np.roll(x,s)).sum() for x in r)==0
            return [x.tolist() for x in r]
res={}
for m in (13,23,25,29):
    r=solve(m); res[m]=r; print(m,r is not None,flush=True)
json.dump(res,open("will.json","w"))
