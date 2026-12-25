import re
src=open('or5.py').read().split("blocks={};rows=[]")[0]; exec(src)
K=len(H);sl=np.zeros(K);nb=None
for l in open('/root/lab/tmp/o5.sol'):
    s=l.split()
    if len(s)==5 and s[0]=='2' and s[1]=='4' and s[2]==s[3] and int(s[2])<=K: sl[int(s[2])-1]=float(s[4])
print('tight',(sl<1e-5).sum(),K)
D={}
for q,s in enumerate(H):
    for p in P5:
        code=0;pos={v:i for i,v in enumerate(p)}
        for a,(x,y,z) in enumerate(T):
            vs=(p[x],p[y],p[z]);t=tuple(sorted(vs));v,o=s[t]
            if ((vs[0]>vs[1])+(vs[0]>vs[2])+(vs[1]>vs[2]))%2:o=-o
            code|=((0 if v<0 else 1+vs.index(v))|(4 if o>0 else 0))<<(3*a)
        D[code]=q
open('/root/lab/tmp/s5o.txt','w').write('\n'.join(f"{k} {float(sl[q])!r}" for k,q in D.items()));print(len(D))
