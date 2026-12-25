"""Small HLT Todd-Coxeter (index of subgroup). usage: import tc; tc.enum(ngens, rels, subgens, maxc)
gens 1..n, inverse = -g"""
import sys
def enum(n,rels,sub,maxc=2000000,table=False):
    idx=lambda g: 2*(g-1) if g>0 else 2*(-g-1)+1
    R=[[idx(g) for g in r] for r in rels]; S=[[idx(g) for g in r] for r in sub]
    m=2*n; T=[[-1]*m]; p=[0]
    def find(a):
        while p[a]!=a: p[a]=p[p[a]]; a=p[a]
        return a
    def coinc(a,b):
        q=[(a,b)]
        while q:
            a,b=q.pop(); a=find(a); b=find(b)
            if a==b: continue
            if a>b: a,b=b,a
            p[b]=a; rb=T[b]
            for x in range(m):
                c=rb[x]
                if c<0: continue
                rb[x]=-1
                if T[c][x^1]==b: T[c][x^1]=-1
                a2=find(a); c2=find(c)
                if T[a2][x]>=0: q.append((T[a2][x],c2))
                elif T[c2][x^1]>=0: q.append((T[c2][x^1],a2)); 
                else: T[a2][x]=c2; T[c2][x^1]=a2
    def scan(c,w,fill):
        while True:
            c=find(c); f=c;i=0;b=c;j=len(w)-1
            while i<=j and T[f][w[i]]>=0: f=find(T[f][w[i]]); i+=1
            if i>j:
                if f!=b: coinc(f,b)
                return
            while j>=i and T[b][w[j]^1]>=0: b=find(T[b][w[j]^1]); j-=1
            if j<i: coinc(f,b); return
            if j==i: T[f][w[i]]=b; T[b][w[i]^1]=f; return
            if not fill: return
            T.append([-1]*m); k=len(T)-1; p.append(k); T[f][w[i]]=k; T[k][w[i]^1]=f
    for w in S: scan(0,w,True)
    c=0
    while c<len(T):
        if p[c]==c:
            for w in R:
                if p[c]!=c: break
                scan(c,w,True)
            if p[c]==c:
                for x in range(m):
                    if T[c][x]<0:
                        T.append([-1]*m); k=len(T)-1; p.append(k); T[c][x]=k; T[k][x^1]=c
        c+=1
        if len(T)>maxc: return None
    if table:
        live=[i for i in range(len(T)) if p[i]==i]; ix={c:i for i,c in enumerate(live)}
        return [[ix[find(T[c][2*g])] for c in live] for g in range(n)]
    return sum(1 for i in range(len(T)) if p[i]==i)
