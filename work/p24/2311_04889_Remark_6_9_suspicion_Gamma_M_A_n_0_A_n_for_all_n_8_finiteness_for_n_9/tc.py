"""Todd-Coxeter (HLT + lookahead-free) for E(k): generators t_{ab} (a<b<=k), t^2=1, disjoint ones commute,
t12 t34 t13 t24 t14 t23 = 1 for every 4-set (all arrangements).  Also the group Gamma(A_n) itself."""
import sys, itertools as I
def tc(ng, rels, sub, limit):
    # involutory generators only: table[c][g]
    T=[[-1]*ng]; par=[0]; 
    def find(c):
        while par[c]!=c: par[c]=par[par[c]]; c=par[c]
        return c
    live=1
    def merge(a,b):
        nonlocal live
        q=[(a,b)]
        while q:
            a,b=q.pop(); a=find(a); b=find(b)
            if a==b: continue
            if a>b: a,b=b,a
            par[b]=a; live-=1
            for g in range(ng):
                d=T[b][g]
                if d<0: continue
                T[b][g]=-1
                if T[d][g]==b: T[d][g]=-1
                d=find(d); a2=find(a)
                if T[a2][g]>=0: q.append((T[a2][g],d))
                elif T[d][g]>=0: q.append((T[d][g],a2))
                else: T[a2][g]=d; T[d][g]=a2
    def scan(c,w,fill):
        nonlocal live
        while True:
            f=b=find(c); i=0; j=len(w)-1
            while i<=j and T[f][w[i]]>=0: f=find(T[f][w[i]]); i+=1
            if i>j:
                if f!=b: merge(f,b)
                return
            while j>=i and T[b][w[j]]>=0: b=find(T[b][w[j]]); j-=1
            if j<i: merge(f,b); return
            if i==j: T[f][w[i]]=b; T[b][w[i]]=f; return
            if not fill: return
            n=len(T); T.append([-1]*ng); par.append(n); live+=1
            T[f][w[i]]=n; T[n][w[i]]=f
    for w in sub: scan(0,w,True)
    c=0
    while c<len(T):
        if len(T)>limit: return None,len(T)
        for w in rels:
            if par[c]!=c: break
            scan(c,w,True)
        if par[c]==c:
            for g in range(ng):
                if T[c][g]<0:
                    n=len(T); T.append([-1]*ng); par.append(n); live+=1; T[c][g]=n; T[n][g]=c
        c+=1
    return live,len(T)
def E(k):
    P=list(I.combinations(range(k),2)); ix={p:i for i,p in enumerate(P)}
    R=[]
    for u,v in I.combinations(P,2):
        if not set(u)&set(v): R.append([ix[u],ix[v]]*2)
    for a,b,c,d in I.combinations(range(k),4):
        A=(ix[a,b],ix[c,d]);B=(ix[a,c],ix[b,d]);C=(ix[a,d],ix[b,c])
        R.append([*A,*B,*C])
    return ix,R
def gam(n):
    P=[]
    for r in range(2,n//2+1,2):
        for s in I.combinations(range(n),2*r):
            def m(s):
                if not s: yield (); return
                for i in range(1,len(s)):
                    for t in m(s[1:i]+s[i+1:]): yield ((s[0],s[i]),)+t
            for t in m(s):
                p=list(range(n))
                for a,b in t: p[a],p[b]=b,a
                P.append(tuple(p))
    ix={p:i for i,p in enumerate(P)}; R=[]
    for u,v in I.combinations(P,2):
        w=tuple(u[i] for i in v)
        if w==tuple(v[i] for i in u) and ix[w]>ix[v]>ix[u]: R+= [[ix[u],ix[v],ix[w]],[ix[v],ix[u],ix[w]]]
    return ix,R
if __name__=="__main__":
    k=int(sys.argv[2]); lim=int(sys.argv[3])
    if sys.argv[1]=="E":
        ix,R=E(k)
        for sk in range(1,k):
            sub=[[g] for (a,b),g in ix.items() if b<sk]
            print("E",k,"index of E on",sk,"points:",tc(len(ix),R,sub,lim),flush=True)
    else:
        ix,R=gam(k)
        sub=[[g] for p,g in ix.items() if p[k-1]==k-1]
        print("Gamma(A_%d): gens %d; index of image of A_%d:"%(k,len(ix),k-1),tc(len(ix),R,sub,lim),flush=True)
