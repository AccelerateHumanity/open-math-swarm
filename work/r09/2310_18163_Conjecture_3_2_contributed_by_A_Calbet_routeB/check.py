# Independent checks: (1) the 15-element ordered system; (2) rank of D over GF(2) against the formula.
import itertools
from math import comb
f=lambda a,b,s=99: sum(2**(i-2)*comb(a+b-2*i,a-i) for i in range(2,min(a,b,s+1)+1))
L=[l.strip() for l in open('skew15.txt') if set(l.strip())<=set('.ABC') and l.strip()]
S=[({i for i,c in enumerate(l) if c in 'AC'},{i for i,c in enumerate(l) if c in 'BC'}) for l in L]
assert all(len(A)==4 and len(B)==4 and len(A&B)==2 for A,B in S)
C=[A&B for A,B in S]
viol=lambda i,j:any(S[i][0]&S[j][1]<=c for c in C)
for name,ok in(('i<j',all(not viol(i,j) for i in range(len(S)) for j in range(i+1,len(S)))),('i>j',all(not viol(i,j) for i in range(len(S)) for j in range(i)))): print(name,ok)
print('size',len(S),'conjectured bound',f(4,4))
def rank(rows):
    piv={}
    for r in rows:
        while r:
            h=r.bit_length()
            if h in piv: r^=piv[h]
            else: piv[h]=r; break
    return len(piv)
for n in range(2,11):
  for s in range(n//2+1):
    for a in range(2,n+1):
      b=n+2-a
      idx={c:k for k,c in enumerate(itertools.combinations(range(n),a-2))}
      rows=[]
      for A in itertools.combinations(range(n),a):
        r=0
        for t in range(s):
          if 2*t in A and 2*t+1 in A: r^=1<<idx[tuple(x for x in A if x//2!=t)]
        rows.append(r)
      form=sum(2**(i-2)*comb(a+b-2*i,a-i) for i in range(2,min(a,s+1)+1))
      assert rank(rows)==form,(n,s,a,rank(rows),form)
print('rank formula verified n<=10')
assert all(f(a,b)==sum((-1)**j*comb(a+b-2,a-2-2*j) for j in range(a) if a-2-2*j>=0) for a in range(2,14) for b in range(a,20)); print('alternating form ok')
