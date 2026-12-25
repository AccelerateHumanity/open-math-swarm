import subprocess,numpy as np
import sys; sys.argv=['x','5']
src=open('search.py').read().split("cmd=[")[0]; exec(src)
def comps(n,a):
    full=(1<<n)-1;c=[full&~a[i]&~(1<<i) for i in range(n)]
    seen=0;o=[]
    for i in range(n):
        if seen>>i&1: continue
        k=1<<i;fr=k
        while fr:
            v=fr.bit_length()-1;fr&=~(1<<v);nw=c[v]&~k;k|=nw;fr|=nw
        o.append(k);seen|=k
    return o,c
for n in range(2,10):
    res=[]
    lines=subprocess.run(['nauty-geng','-cq',str(n)],capture_output=True,text=True).stdout.split()
    N=len(lines)
    for k in range(0,N,20000):
        ch=lines[k:k+20000];D=[dec(s)[1] for s in ch]
        A=np.array([[[a[i]>>j&1 for j in range(n)] for i in range(n)] for a in D],float)
        e=np.linalg.eigvalsh(A);sp=np.where(e>0,e,0).sum(1)
        for i in np.nonzero(sp-np.floor(sp+1e-9)<.36)[0]:
            f=sp[i]-n+max(m.bit_count() for m in mis(n,D[i]))
            if f<.36: res.append((f,ch[i],D[i]))
    res.sort(key=lambda t:t[0])
    print(n,len(res))
    for f,s,a in res[:60]:
        o,c=comps(n,a)
        mp=all(((c[i]|1<<i)==k) for k in o for i in range(n) if k>>i&1)
        print("  %.4f"%f,s,"multipartite "+str(sorted(k.bit_count() for k in o)) if mp else ("IMPERFECT" if imperf(n,a) else "other")+" co-comps "+str(sorted(k.bit_count() for k in o))+" deg "+str(sorted(x.bit_count() for x in a)))
