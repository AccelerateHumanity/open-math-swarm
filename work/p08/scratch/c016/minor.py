from drinfeld import *
import sys
def detp(M,p):
    M=[r[:] for r in M]; n=len(M); d=1
    for col in range(n):
        piv=next((r for r in range(col,n) if M[r][col]%p),None)
        if piv is None: return 0
        if piv!=col: M[col],M[piv]=M[piv],M[col]; d=-d
        d=d*M[col][col]%p; iv=pow(M[col][col],p-2,p)
        for r in range(col+1,n):
            f=M[r][col]*iv%p
            if f: M[r]=[(x-f*y)%p for x,y in zip(M[r],M[col])]
    return d%p
if __name__=="__main__":
 for (p,rr) in [(3,1),(5,1),(7,1),(3,2),(11,1),(5,2),(3,3)]:
     q=p**rr; fails=[]; cnt=0
     for j in range(q-1):
         for n in range(1,int(sys.argv[1]),2):
             T=Tmat(q,p,j,n); r=rank_p(T,p)
             if r==0: continue
             c=(n+1)//2
             S=list(range(n-r,n))
             cnt+=1
             if n-r+1<=c: fails.append((j,n,r,'r>=half')); continue
             if detp([[T[a][b] for b in S] for a in S],p)==0: fails.append((j,n,r))
     print(q,cnt,fails[:20],len(fails),flush=True)
