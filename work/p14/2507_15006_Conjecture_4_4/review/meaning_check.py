"""Independent check of the two examples from the paper's definitions, and exhaustive
maximum type of leaves for small genus (tree search by removing generators > F)."""
def data(gaps, N=400):
    G=set(gaps); L=[x for x in range(N) if x not in G]; S=set(L); F=max(G)
    nz=[x for x in L if x]
    closed=all(a+b not in G for a in nz if a<=F for b in nz if b<=F)
    m=nz[0]
    # x<-F-1.. : x+l in L for all l; x in Z\L, x<=F; test all x in [-2F-2,F]
    PF=[x for x in range(-2*F-2,F+1) if x not in S and all((x+l) in S for l in nz if l<=3*F+4)]
    gens=[x for x in nz if x<=F+m+1 and not any((x-a) in S and x-a>0 for a in nz if a<x)]
    return dict(closed=closed,m=m,F=F,g=len(G),t=len(PF),PF=PF,gens=gens,leaf=max(gens)<=F)
for g in [list(range(1,26))+[28,30]+list(range(33,39))+[51],
          list(range(1,25))+[27,29]+list(range(32,38))+[49]]:
    print(data(g))
# x < -F-1 cannot be PF: take l=-x-1 >= F+1, in L, x+l=-1 not in L.
def bound(g):
    q,r=divmod(g,4); return 2*q-1 if r<2 else 2*q if r==2 else 2*q+1
level=[(1,)]  # genus 1
for g in range(1,21):
    best=0;n=0;nxt=[];dist={}
    for G in level:
        S=set(G);F=G[-1]
        m=next(x for x in range(1,F+2) if x not in S)
        inL=lambda x:x>=0 and x not in S
        ch=[x for x in range(F+1,F+m+1) if not any(inL(a) and inL(x-a) for a in range(1,x//2+1))]
        nxt+= [G+(x,) for x in ch]
        if not ch:
            n+=1
            t=sum(1 for p in G if all(inL(p+l) for l in range(1,F+1) if inL(l)))
            if F==1: t=sum(1 for p in (-1,1) if all(inL(p+l) for l in range(2,9)))
            best=max(best,t); dist[t]=dist.get(t,0)+1
    print(g,len(level),"leaves",n,"max type",best,"bound",bound(g),"by type",[dist[k] for k in sorted(dist)])
    level=nxt
