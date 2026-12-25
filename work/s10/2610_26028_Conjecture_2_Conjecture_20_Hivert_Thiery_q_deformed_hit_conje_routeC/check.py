# dims of C[z]_d / sum_{k>=1} D_k, D_k = sum_i theta_i z_i^k, theta_i = z_i d_i + mu_i (form model), and
# the function model z_i^k theta_i ; ranks mod a large prime. Also tests the upper-bound filtration lemma.
import itertools,random,sys
from fractions import Fraction as Fr
P=2**31-1
def comps(n,d):
    if n==0: return [()] if d==0 else []
    if n==1: return [(d,)]
    return [(a,)+r for a in range(d+1) for r in comps(n-1,d-a)]
def rank(rows):
    piv={};r=0
    for v in rows:
        v=dict(v)
        while v:
            l=min(v)
            if l in piv:
                c=v[l]
                for k,x in piv[l].items():
                    y=(v.get(k,0)-c*x)%P
                    if y: v[k]=y
                    else: v.pop(k,None)
            else:
                inv=pow(v[l],P-2,P); piv[l]={k:x*inv%P for k,x in v.items()}; r+=1; break
    return r
def dim(mu,d,form=True):
    n=len(mu); m=[(Fr(x).numerator*pow(Fr(x).denominator,P-2,P))%P for x in mu]
    B=comps(n,d); idx={b:i for i,b in enumerate(B)}; rows=[]
    for k in range(1,d+1):
        for a in comps(n,d-k):
            v={}
            for i in range(n):
                b=list(a); b[i]+=k; c=((a[i]+(k if form else 0))+m[i])%P
                if c: v[idx[tuple(b)]]=c
            if v: rows.append(v)
    return len(B)-rank(rows)
def pred(n):
    p=[1]
    for i in range(1,n+1):
        q=[0]*(len(p)+i-1)
        for a,x in enumerate(p):
            for j in range(i): q[a+j]+=x
        p=q
    return p
def good(mu):
    n=len(mu)
    for r in range(1,n+1):
        for J in itertools.combinations(mu,r):
            s=-sum(J)
            if Fr(s).denominator==1 and s>=r: return False
    return True
if __name__=="__main__":
    random.seed(1)
    for n,D,tr in ((1,6,10),(2,8,60),(3,9,60),(4,9,14)):
        f=pred(n); g=b=bs=0
        for _ in range(tr):
            q=random.choice([1,2,3,4]); mu=[Fr(random.randint(-2*q,q),q) for _ in range(n)]
            h=[dim(mu,d) for d in range(D+1)]; e=[f[d] if d<len(f) else 0 for d in range(D+1)]
            assert all(x>=0 for x in h)
            if good(mu): g+=1; assert h==e,(mu,h,e)
            else: b+=1; bs+= h!=e
        print(n,"good",g,"all as predicted; bad",b,"of which singular",bs)
    for n in (2,3,4):
        for r in range(2,n+1):
            for s in range(1,r):
                mu=[Fr(-s,r)]*n; print(n,mu[0],[dim(mu,d,False) for d in range(10)])
