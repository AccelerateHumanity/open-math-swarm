# random search: linear matroids over GF(2),GF(3),GF(5) with low-weight columns, truncations, sparse structures
import sys,random,itertools,time
import hbeta as H
def flats_linear(cols,q):
    n=len(cols); r=len(cols[0])
    def red(v,B):
        v=list(v)
        for p,b in B:
            if v[p]:
                c=v[p]; v=[(x-c*y)%q for x,y in zip(v,b)]
        return v
    def ins(v,B):
        p=next(i for i,x in enumerate(v) if x); inv=pow(v[p],q-2,q); v=[x*inv%q for x in v]
        return [(pp,[(x-b[p]*y)%q for x,y in zip(b,v)]) for pp,b in B]+[(p,v)]
    lev=[{0:[]}]
    while True:
        nxt={}
        for f,B in lev[-1].items():
            seen=f
            for a in range(n):
                if seen>>a&1: continue
                v=red(cols[a],B)
                B2=ins(v,B); g=0
                for c in range(n):
                    if (f>>c&1) or not any(red(cols[c],B2)): g|=1<<c
                seen|=g; nxt.setdefault(g,B2)
        if not nxt: break
        lev.append(nxt)
    return [sorted(l) for l in lev]
random.seed(int(sys.argv[1])); T0=time.time(); lim=float(sys.argv[2]); cnt=0; best=[]
rec={}
while time.time()-T0<lim:
    q=random.choice([2,2,3,5]); r=random.randint(4,8); n=random.randint(r+1,13); w=random.choice([2,3,r])
    cols=set()
    tries=0
    while len(cols)<n and tries<200:
        tries+=1
        s=random.sample(range(r),random.randint(1,min(w,r))); v=[0]*r
        for i in s: v[i]=random.randrange(1,q)
        inv=pow(v[min(s)],q-2,q); cols.add(tuple(x*inv%q for x in v))
    cols=list(cols); L=flats_linear(cols,q); m=len(cols)
    while len(L)-1>=4:
        if max(map(len,L))<=300:
            h,h0,d=H.report((q,cols,'rank',len(L)-1),L,m); cnt+=1; R=len(h)-1
            for k in range(1,R):
                x=h[k]**2/(h[k-1]*h[k+1])
                if x<rec.get((R,k),99): rec[R,k]=x; 
            for k in range(1,R):
                if d[k]<min(max(d[:k]),max(d[k+1:])): print('dip',d,cols,q)
        L=L[:-2]+[L[-1]]
print(cnt,{k:round(v,3) for k,v in sorted(rec.items())})
