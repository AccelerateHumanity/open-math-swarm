from kron import *
def hstrips(lam,k):
    out=[]
    def rec(i,acc,left):
        if i==len(lam):
            if left==0: out.append(tuple(a for a in acc if a))
            return
        nxt=lam[i+1] if i+1<len(lam) else 0
        for t in range(min(left,lam[i]-nxt)+1): rec(i+1,acc+[lam[i]-t],left-t)
    rec(0,[],k); return out
prev={0:({():1},{():1}),1:G(1),2:G(2)}
for m in range(2,int(sys.argv[1])+1):
    g,f=G(m); prev[m]=(g,f); N=m*(m+1)//2
    bad=[l for l in g if g[l]<=f[l]]
    ga=prev[m-1][0]; gb=prev[m-2][0]
    h=[(sum(ga[e] for e in hstrips(l,m)),g[l],l) for l in g]
    r=[(sum(gb[u] for u,_ in ribbons(l,2*m-1)),g[l],l) for l in g]
    print(m,len(g),'nonstrict',bad[:4],'| hstrip viol',sum(a>b for a,b,_ in h),[x for x in h if x[0]>x[1]][:3],'| ribbon viol',sum(a>b for a,b,_ in r),[x for x in r if x[0]>x[1]][:3],'equal',sum(a==b for a,b,_ in r),[x for x in r if x[0]==x[1]][:6],flush=True)
