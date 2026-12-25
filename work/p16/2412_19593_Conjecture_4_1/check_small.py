"""Independent check in explicit coordinates (no Cartan matrix, no recursion over w).
Also evaluates the inversion formulas of the authors' program (element.hpp, types B and D)."""
from itertools import permutations, product
from collections import Counter
def signed(n, even=False):
    for p in permutations(range(1,n+1)):
        for s in product((1,-1),repeat=n):
            if not even or s.count(-1)%2==0: yield tuple(a*b for a,b in zip(p,s))
def poly(c): return [c[i] for i in range(max(c)+1)]
# positive roots e_j-e_i, e_i+e_j (i<j), and e_i (B), 2e_i (C); simple: e_{i+1}-e_i and e_1 | 2e_1 | e_1+e_2
def roots(T,n):
    off={'B':0,'C':1,'D':2}[T]   # ht(e_i+e_j)=i+j-off
    r=[((i,-1),(j,1),j-i) for i in range(1,n+1) for j in range(i+1,n+1)]
    r+=[((i,1),(j,1),i+j-off) for i in range(1,n+1) for j in range(i+1,n+1)]
    if T=='B': r+=[((i,1),(i,0),i) for i in range(1,n+1)]
    if T=='C': r+=[((i,1),(i,1),2*i-1) for i in range(1,n+1)]
    return r
def B(T,n,k,h):
    R=[(a,b) for a,b,t in roots(T,n) if (t-h)%k==0]; c=Counter()
    for w in signed(n,T=='D'):   # w(e_i)=sign*e_|w_i|; a root is positive iff its pairing with (1,..,n) is
        c[sum(a[1]*w[a[0]-1]+b[1]*w[b[0]-1]<0 for a,b in R)]+=1
    return poly(c)
def authorsB(n,k,h):
    c=Counter()
    for w in signed(n):
        t=[-x for x in reversed(w)]+[0]+list(w)
        c[sum(t[i]>t[j] for i in range(2*n+1) for j in range(i+h,2*n+1,k))//2]+=1
    return poly(c)
def authorsD(n,k,h):
    c=Counter()
    for w in signed(n,True):
        t=(0,)+w
        c[sum(((j-i)%k==h and t[i]>t[j])+((2*n-i-j)%k==h and -t[i]>t[j]) for i in range(1,n) for j in range(i+1,n+1))]+=1
    return poly(c)
def G2(k,h):
    # roots at angles 30*j degrees, j even: short; W = {j->2a+j, j->2a-j}; simple roots 0 (short) and 5 (long)
    ht={0:1,1:4,2:3,3:5,4:2,5:1}   # positive roots 0..5
    c=Counter()
    for a in range(6):
        for s in (1,-1): c[sum((2*a+s*j)%12>5 for j in ht if (ht[j]-h)%k==0)]+=1
    return poly(c)
if __name__=="__main__":
    print("G2 k=3 h=2",G2(3,2))
    print("B3 k=3 h=1",B('B',3,3,1)," C3 k=4 h=1",B('C',3,4,1)," D4 k=3 h=2",B('D',4,3,2))
    print("B4 k=4 h=3",B('B',4,4,3)," B4 k=5 h=2",B('B',4,5,2)," C4 k=4 h=2",B('C',4,4,2)," B5 k=5 h=4",B('B',5,5,4))
    for n in (3,4,5):
        for h in (1,2): print(f"B{n} k=3 h={h}: definition {B('B',n,3,h)}\n            authors' formula {authorsB(n,3,h)}")
    for h in (1,2): print(f"D4 k=3 h={h}: definition {B('D',4,3,h)}  authors' formula {authorsD(4,3,h)}")
    print("B4 k=2 h=1",B('B',4,2,1),authorsB(4,2,1)); print("D4 k=2 h=1",B('D',4,2,1),authorsD(4,2,1))
