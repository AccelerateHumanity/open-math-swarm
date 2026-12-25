"""Exhaustive search of 5-step increasing paths e -> s_b whose label set A is pairwise 'empty':
no norm-2 lattice vector lies strictly inside cone(x,y) for x,y in A (so A is certainly 2-closed), b not in A."""
from sat_search import *
from math import gcd
def empty(B,x,y,memo={}):
    k=(x,y) if x<y else (y,x)
    kk=(str(B),k)
    if kk in memo: return memo[kk]
    n,ip=setup(B); c=ip(x,y); d=0
    for i in range(n):
        for j in range(i): d=gcd(d,x[i]*y[j]-x[j]*y[i])
    ok=True
    if c<0: ok = c==0  # c<0: s_x(y) is inside the cone
    else:
        # z=(p x+q y)/d, p,q>0, norm: p^2+q^2+c p q=d^2
        for p in range(1,d):
            for q in range(1,d):
                if p*p+q*q+c*p*q==d*d and all((p*a+q*b)%d==0 for a,b in zip(x,y)): ok=False
    memo[kk]=ok; return ok
def run(B,b,maxn=3000):
    r=interval(B,b,maxn)
    if r is None: return []
    I,t,S=r; out=[]
    up={w:[] for w in S}
    for w,L in S.items():
        for a,u in L: up[u].append((a,w))
    first={w:a for a,w in up[I]}
    def dfs(w,lab):  # downwards from t; labels reversed
        if len(lab)==4:
            if w in first and first[w]!=b:
                a=first[w]
                if all(a==x or empty(B,a,x) for x in lab): out.append([a]+lab[::-1])
            return
        for a,u in S[w]:
            if a!=b and u!=I and all(a==x or empty(B,a,x) for x in lab): dfs(u,lab+[a])
    dfs(t,[]); 
    return out
if __name__=="__main__":
    fam={'inf,3':gcm(3,[(0,1,2),(1,2,1)]),'inf,inf':gcm(3,[(0,1,2),(1,2,2)]),'3,3,inf':gcm(3,[(0,1),(1,2),(0,2,2)]),
     '3,inf,inf':gcm(3,[(0,1),(1,2,2),(0,2,2)]),'univ3':gcm(3,[(0,1,2),(1,2,2),(0,2,2)]),'A2~':gcm(3,[(0,1),(1,2),(2,0)]),
     'K4':gcm(4,[(i,j) for i in range(4) for j in range(i)]),'A3~':gcm(4,[(0,1),(1,2),(2,3),(3,0)]),
     'inf33':gcm(4,[(0,1,2),(1,2),(2,3)]),'3inf3':gcm(4,[(0,1),(1,2,2),(2,3)]),'tri+pend':gcm(4,[(0,1),(1,2),(2,0),(0,3)])}
    for nm,B in fam.items():
        t0=time.time();best=[];k=0
        for b in roots(B,int(sys.argv[1])):
            if time.time()-t0>float(sys.argv[2]): break
            k+=1
            for P in run(B,b,800): best.append((max(map(max,P+[b])),len(set(P)),b,P))
        best.sort(); print(nm,B,"roots",k,"last",b,"found",len(best)); [print('  ',x) for x in best[:6]]
        sys.stdout.flush()
