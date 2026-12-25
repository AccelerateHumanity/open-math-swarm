# Sprague-Grundy values of CRIM rectairs (arXiv 2606.16828, Conjectures 2-5)
import sys
sys.setrecursionlimit(10**6)
memo={():0}
def conj(l):
    return tuple(sum(1 for x in l if x>j) for j in range(l[0])) if l else ()
def rows(l):
    return {l[:i]+l[i+1:] for i in range(len(l)) if i==0 or l[i]!=l[i-1]}
def cols(l):
    s=set();ds=sorted(set(l))
    for d in ds: s.add(tuple(y for y in (x-(x>=d) for x in l) if y))
    return s
def opts(l): return rows(l)|cols(l)
def key(l):
    c=conj(l); return min(l,c)
def g(l):
    l=key(l)
    if l in memo: return memo[l]
    s={g(m) for m in opts(l)}
    v=0
    while v in s: v+=1
    memo[l]=v
    return v
def R(r,c,k): return tuple([c]*(r-k)+[c-i for i in range(1,k+1)])
if __name__=="__main__":
    N=int(sys.argv[1])
    for r in range(1,N+1):
        print('r',r,'Rrr',[g(R(r,r,k)) for k in range(r)],'Rr,r-1',[g(R(r,r-1,k)) for k in range(r-1)],len(memo),flush=True)
