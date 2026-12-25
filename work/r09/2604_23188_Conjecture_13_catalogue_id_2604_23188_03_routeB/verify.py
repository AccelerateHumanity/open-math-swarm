"""Checks Lemma 1 (centre-run lemma) and Theorem 2 of writeup.md.
exhaustive for n <= N, then random words with few b's and long a-runs."""
import sys, random
from collections import Counter
def check(w, brute=True):
    n=len(w); P=[0]
    for ch in w: P.append(P[-1]+(ch=='b'))
    B=P[n]; A=n-B; sq=set()
    for m in range(1,n//2+1):
        for x in range(m,n-m+1):
            if P[x+m]-2*P[x]+P[x-m]==0: sq.add(w[x-m:x+m])
    pos=[-1]+[i for i in range(n) if w[i]=='b']+[n]
    gaps=[(pos[i]+1,pos[i+1]) for i in range(B+1)]
    by={}                                  # mixed squares by length of the a-run touching the centre
    for s in sq:
        if 'a' in s and 'b' in s:
            m=len(s)//2; i=j=m
            while i>0 and s[i-1]=='a': i-=1
            while j<2*m and s[j]=='a': j+=1
            if j>i: by.setdefault(j-i,set()).add(m)
    for c,(l,r) in enumerate(gaps):
        p=r-l
        if p==0 or c in (0,B): continue
        q=min(p,l,n-r)
        rng=range(p//2+1,(p+q)//2+1)
        got=sum(m in by.get(p,()) for m in rng)
        assert got>=len(rng)-min(c,B-c),(w,c)
        assert 2*len(rng)>=q-1
    if B>=1 and A>=1:
        mult=Counter(r-l for l,r in gaps if r>l); mu=max(2,max(mult.values()))
        beta=max(len(t) for t in w.split('a'))
        assert len(sq)-beta//2 >= A/(2*mu)-B*B/4-B/2-1e-9,(w,)
        return len(sq)-(beta//2+A/(2*mu)-B*B/4-B/2)
if __name__=='__main__':
    N=int(sys.argv[1]); lo=99
    for n in range(2,N+1):
        for x in range(2**n): 
            d=check(format(x,'0%db'%n).replace('0','a').replace('1','b'))
            if d is not None: lo=min(lo,d)
    print('exhaustive n <=',N,'ok; min slack',lo)
    random.seed(1); lo=99
    for _ in range(int(sys.argv[2])):
        B=random.randint(1,6); T=random.choice([5,20,60])
        pal=[random.randint(0,T) for _ in range(random.randint(1,4))]+[0]
        w='b'.join('a'*(random.choice(pal) if random.random()<.6 else random.randint(0,T)) for _ in range(B+1))
        d=check(w)
        if d is not None: lo=min(lo,d)
    print('random ok; min slack',lo)
