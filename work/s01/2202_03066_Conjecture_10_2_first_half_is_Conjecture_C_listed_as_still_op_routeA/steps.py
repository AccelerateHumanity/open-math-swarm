import sys
from functools import lru_cache
sys.setrecursionlimit(10000)
def parts(n,m=None):
    m=n if m is None else m
    if n==0: yield ();return
    for i in range(min(n,m),0,-1):
        for r in parts(n-i,i): yield (i,)+r
def tr(l): return tuple(sum(1 for x in l if x>j) for j in range(l[0])) if l else ()
def sub(l,k,rows=99):
    def rec(i,left,mx):
        if i==len(l):
            if left==0: yield ()
            return
        for x in range(min(l[i],mx,left),-1,-1):
            for t in rec(i+1,left-x,x): yield (x,)+t
    for t in rec(0,k,k): yield tuple(x for x in t if x)
def lrset(l,e):
    """set of nu with c^l_{e,nu}>0 , via LR fillings"""
    L=len(l);e=tuple(e)+(0,)*(L-len(e))
    cells=[(i,j) for i in range(L) for j in range(l[i]-1,e[i]-1,-1)]
    out=set();fill={}
    def rec(k,c):
        if k==len(cells): out.add(tuple(c));return
        i,j=cells[k];lo=1;hi=len(c)+1
        if (i-1,j) in fill: lo=fill[i-1,j]+1
        if (i,j+1) in fill: hi=min(hi,fill[i,j+1])
        for v in range(lo,hi+1):
            if v==len(c)+1: c2=c+[1]
            elif v==1 or c[v-2]>c[v-1]: c2=c[:];c2[v-1]+=1
            else: continue
            fill[i,j]=v;rec(k+1,c2);del fill[i,j]
    rec(0,[]);return out
odd=lambda nu:sum(x%2 for x in nu)
def step(W,m):
    """lower bound for W_m from W[m-1],W[m-2]"""
    N=m*(m+1)//2;res=[set(),set()]
    for l in parts(N):
        for e in sub(l,N-m):
            if all((l[i+1] if i+1<len(l) else 0)<=(e[i] if i<len(e) else 0) for i in range(len(l))):
                for z in (0,1):
                    if e in W[m-1][z]: res[z].add(l)
        if m>=3:
            for e in sub(l,N-2*m+1):
                a=[z for z in (0,1) if e in W[m-2][z]]
                if not a or (l in res[0] and l in res[1]): continue
                c=tr(l);d=tr(e);d=d+(0,)*(len(c)-len(d))
                if max(x-y for x,y in zip(c,d))>4: continue
                for nu in lrset(l,e):
                    if len(nu)>4: continue
                    s=0 if odd(nu)==1 else 1
                    for z in a: res[z^s].add(l)
    return res
def dom(a,b):
    x=y=0
    for i in range(max(len(a),len(b))):
        x+=a[i] if i<len(a) else 0;y+=b[i] if i<len(b) else 0
        if x<y: return False
    return True
E=lambda N:{(N,),(N-1,1),(N-2,2)}
def delta(m):
    if m==3: return (2,)+(1,)*4
    if m==4: return (2,)+(1,)*8
    k=2*m-1;return tuple(sorted([k//4+(1 if i<k%4 else 0) for i in range(4)]+list(delta(m-2)),reverse=True))
if __name__=="__main__":
    # usage: steps.py w3.txt w4.txt [mmax]; the files are outputs of basew for m=3 and m=4
    W={}
    for f in sys.argv[1:3]:
        for line in open(f):
            a=list(map(int,line.split()));W.setdefault(a[0],[set(),set()])
            for z in (0,1):
                if a[1+z]: W[a[0]][z].add(tuple(a[3:]))
    for m in range(3,int(sys.argv[3]) if len(sys.argv)>3 else 7):
        if m>=5: W[m]=step(W,m)
        N=m*(m+1)//2;al=list(parts(N));D=[l for l in al if dom(l,delta(m))]
        print('m',m,'delta',delta(m),'partitions',len(al),'Delta',len(D),'found + ',len(W[m][0]),'- ',len(W[m][1]))
        print('   Delta minus W+ :',[l for l in D if l not in W[m][0]],'  (Delta minus E) minus W- :',[l for l in D if l not in E(N) and l not in W[m][1]],flush=True)
        print('   not found +',len(al)-len(W[m][0]),[l for l in al if l not in W[m][0]][:12])
