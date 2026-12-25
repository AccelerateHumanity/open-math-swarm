# data for small n; independent brute-force count check of Question 1 for small composite n
import itertools,json
from math import gcd
def maxsets(n,p,q):
    D={0,p%n,-p%n,q%n,-q%n,(p-q)%n,(q-p)%n}; N=[0]*n
    for v in range(n):
        for d in D: N[v]|=1<<((v+d)%n)
    best={}
    full=(1<<n)-1
    # maximal independent sets containing 0 (vertex transitive), branch on least uncovered vertex
    def rec(cov,X):
        if cov==full: best.setdefault(len(X),X); return
        u=next(i for i in range(n) if not cov>>i&1)
        for v in range(n):
            if N[u]>>v&1 and not cov>>v&1: rec(cov|N[v],X+[v])
    rec(N[0],[0]); return best
if __name__=="__main__":
    data={}
    for n in (12,14,15,16,18,20,21,22,24,25,26,27,28):
        phi=sum(gcd(i,n)==1 for i in range(n)); L=[]
        uns=0; 
        for p in range(1,n):
            for q in range(1,n):
                if p==q: continue
                if n>15 and n!=14 and p!=1: continue
                b=maxsets(n,p,q)
                if len(b)>1:
                    uns+=1; L.append((p,q,b[min(b)],b[max(b)]))
        if n in(14,15):
            print(n,'ordered unstable pairs',uns,'need',phi*(n-2)); data[n]=L[:phi*(n-2)]
        else:
            L=[x for x in L if x[0]==1]; print(n,'t count',len(L),'of',n-2); data[n]=L
    json.dump(data,open('small.json','w'))
