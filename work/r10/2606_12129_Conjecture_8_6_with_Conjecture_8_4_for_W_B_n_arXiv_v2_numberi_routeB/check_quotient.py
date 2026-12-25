# checks for Conjecture 8.6 (Sections 2-4 of writeup.md)
import sys
from common import *
from middle_enum import enum
def xplus(c,m):
    n=len(c); pl=[i for i in range(n) if c[i]==1]; mi=[i for i in range(n) if c[i]==-1][::-1]
    x=[m+i+1+sum(c[j]==0 for j in range(p)) for i,p in enumerate(mi)]
    return tuple(x+[sum(c[j]<1 for j in range(p,n)) for p in pl])
def xminus(c,m):
    n=len(c); pl=[i for i in range(n) if c[i]==1]; mi=[i for i in range(n) if c[i]==-1][::-1]
    return tuple([m+p+1 for p in mi]+[sum(c[j]==0 for j in range(p,n)) for p in pl])
def fplus(i,v,m): return v if v<=m+i-1 else v-1      # x_i>=v => x_{i-1}>=f  (i 1-based)
def fminus(i,v,m): return v if v<=m else v+1
def words(n,m):
    k=n-m
    w1=[a for i in range(1,k+1) for a in list(range(m,-1,-1))+list(range(1,n-i+1))]
    # (ii): omega_{k+j-1,j}, j=1..n-k (paper letters s_a = our n-a) then omega_{n,i}
    w2=[n-a for j in range(1,m+1) for a in range(k+j-1,j-1,-1)]+[n-a for i in range(1,k+1) for a in range(n,i-1,-1)]
    p1=[n-a for i in range(1,k+1) for a in list(range(k,n+1))+list(range(n-1,i-1,-1))]
    assert p1==w1; return w1,w2
def sortset(w,om):
    # greedy lexicographically first reduced subword: take letter s if s is a left descent of the rest
    n=len(w); out=[]
    for i,s in enumerate(om):
        u=left(w,s)
        if length(u)<length(w): out.append(i); w=u
    assert length(w)==0; return frozenset(out)
def main(N,Nenum):
  for n in range(2,N+1):
    for m in range(0,n):
        k=n-m; Q=quotient(n,m); W={std(c,m):c for c in Q}; el=list(W)
        up,L=covers(el,n)
        A=set();B=set()
        for a in el:
            for b,weak in up[a].items():
                if weak: continue
                x,y=W[a],W[b]; d=[i for i in range(n) if x[i]!=y[i]]; assert len(d)==2
                p,q=d; mid=x[p+1:q]
                if (x[p],x[q],y[p],y[q])==(0,1,1,0) and mid and set(mid)=={-1}: A.add((a,b))
                elif (x[p],x[q],y[p],y[q])==(-1,0,0,-1) and mid and set(mid)=={1}: B.add((a,b))
                else: raise Exception((x,y))
        strict={(a,b) for a in el for b in up[a] if not up[a][b]}; assert strict==A|B
        Np={a:[b for b in up[a] if up[a][b] or (a,b) in B] for a in el}
        Nm={a:[b for b in up[a] if up[a][b] or (a,b) in A] for a in el}
        assert (Np==Nm)==(m==0 or k==1)
        for E,xf,ff,top in ((Np,xplus,fplus,lambda i:2*m+i),(Nm,xminus,fminus,lambda i:2*m+k-i+1)):
            X={a:xf(W[a],m) for a in el}
            allowed={x for x in product(*[range(top(i)+1) for i in range(1,k+1)]) if all(x[i-1]==0 or x[i-2]>=ff(i,x[i-1],m) for i in range(2,k+1))} if n<=6 else None
            if allowed is not None: assert set(X.values())==allowed and len(allowed)==len(el)
            inv={v:a for a,v in X.items()}
            for a in el:
                assert sum(X[a])==L[a]
                ups=[inv.get(X[a][:i]+(X[a][i]+1,)+X[a][i+1:]) for i in range(k)]
                assert {u for u in ups if u}==set(E[a])
        w1,w2=words(n,m)
        for om,E in ((w1,Np),(w2,Nm)):
            S={a:sortset(a,om) for a in el}; inv={s:a for a,s in S.items()}; assert len(inv)==len(el)
            assert all(len(S[a])==L[a] for a in el)
            for a in el:
                ups={inv[S[a]|{i}] for i in range(len(om)) if i not in S[a] and S[a]|{i} in inv}
                assert ups==set(E[a]),(n,m)
        if n<=Nenum:
            res,_=enum(el,n); res=[{a:set(E[a]) for a in el} for E in res if is_distributive(el,E,L)]
            tgt=[{a:set(E[a]) for a in el} for E in ([Np] if m==0 or k==1 else [Np,Nm])]
            assert len(res)==len(tgt) and all(t in res for t in tgt)
        print('n',n,'m',m,'k',k,'ok',len(el),'enumerated' if n<=Nenum else '',flush=True)
if __name__=='__main__': main(int(sys.argv[1]),int(sys.argv[2]))
