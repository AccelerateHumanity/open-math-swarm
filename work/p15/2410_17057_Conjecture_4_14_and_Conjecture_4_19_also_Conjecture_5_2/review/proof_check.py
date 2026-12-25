# Independent check. Direct definition of the pattern (triple loop), all of S_n for n<=8 and,
# for n=9, all of S_9 for 1 23; compares with the list in solution.lean.
import re,sys
from itertools import permutations
from collections import Counter
from functools import lru_cache
def c123(s): # top first; x..y z, y z adjacent, x<y<z
    return any(s[j]<s[j+1] and any(s[i]<s[j] for i in range(j)) for j in range(len(s)-1))
def c321(s):
    return any(s[j]>s[j+1] and any(s[i]>s[j] for i in range(j)) for j in range(len(s)-1))
def SC(t,bad):
    st=[];out=[]
    for x in t:
        while st and bad([x]+st): out.append(st.pop(0))
        st.insert(0,x)
    return tuple(out+st)
assert SC((5,1,4,3,6,2),c123)==(6,3,2,4,1,5)
w=(7,6,5,4,3,2,8,1,9)
cnt={}
for n in range(2,9):
    c=Counter(SC(t,c123) for t in permutations(range(1,n+1)))
    d=Counter(SC(t,c321) for t in permutations(range(1,n+1)))
    cnt[n]=c
    m=max(c.values()); assert m==max(d.values())
    assert all(d[tuple(n+1-a for a in p)]==v for p,v in c.items())
    vals=sorted(Counter(c.values()).items(),reverse=True)
    print(n,'max',m,'2^(n-2)',2**(n-2),'attained by',[p for p in c if c[p]==m],'top values',vals[:4],'#with 2^(n-3):',sum(v*2**3==2**n for v in c.values()))
    if n>=4: assert 8*4*c[tuple(range(n-2,1,-1))+(n-1,1,n)]==n*2**n
c=Counter();pre=[]
for t in permutations(range(1,10)):
    p=SC(t,c123);c[p]+=1
    if p==w: pre.append(t)
print('n=9 count of 765432819:',len(pre),'max',max(c.values()),[p for p in c if c[p]==max(c.values())],Counter(c.values()).most_common(0),sorted(set(c.values()))[-4:])
src=open('../solution.lean').read();src=src[src.index('def pre9'):src.index('def w9')]
L=[tuple(int(a)+1 for a in m.split(',')) for m in re.findall(r'\[([\d,]+)\]',src)]
print('Lean list',len(L),len(set(L)),'equals all preimages:',sorted(L)==sorted(pre))
q=tuple(10-a for a in w); print('3 21, complement: ',len({tuple(10-a for a in t) for t in pre if SC(tuple(10-a for a in t),c321)==q}),'preimages of',q)
# recursion (1)
def std(s):
    r={a:i for i,a in enumerate(sorted(s))};return tuple(r[a] for a in s)
@lru_cache(None)
def F(p):
    n=len(p)
    if n==0:return 1
    if p[-1]==0:return F(std(p[:-1]))      # last letter minimum
    if p[-1]!=n-1:return None
    s=p[:-1];mins=[i+1 for i in range(n-1) if all(s[k]>s[i] for k in range(i))]
    if s[-1]!=min(s):return 0
    g={0:1}
    for e in mins:
        t=0
        for b in g:
            f=F(std(s[b:e-1]))
            if f is None:return None
            t+=g[b]*f
        g[e]=t
    return g[n-1]
cnt[9]=c;chk=un=0
for n in cnt:
    for p in permutations(range(1,n+1)):
        if p[-1]==n:
            f=F(std(p))
            if f is None: un+=1
            else:
                chk+=1;assert f==cnt[n][p],(p,f)
print('recursion (1) agrees on',chk,'perms ending in n; not determined',un)
# M_n attained ending in n
for n in cnt: assert max(cnt[n].values())==max(v for p,v in cnt[n].items() if p[-1]==n)
# (2)
N=120
A={}
def sig(p,q):
    k=p+q; lows=list(range(k-1,-1,-1)); s=lows[:p]
    for i in range(q): s+=[k+i,lows[p+i]]
    return tuple(s+[p+2*q])
def val(p,q):
    if (p,q) in A:return A[p,q]
    if q==0:r=1 if p==0 else 2**(p-1)
    elif p==0:r=val(2,q-1)
    else:r=sum(val(p,q-j)*val(0,j-1) for j in range(1,q+1))+sum(val(p-i,0)*val(i,q-1) for i in range(1,p+1))
    A[p,q]=r;return r
for q in range(6):
    for p in range(9): assert F(sig(p,q))==val(p,q),(p,q)
for q in range(75):
    for p in range(0,152-2*q): val(p,q)
S=lambda m:sum(val(m-2*q,q) for q in range((m-1)//2+1))
print('(2) ok; S ratio at 150',S(150)/S(149),(3+3**.5)/2)
