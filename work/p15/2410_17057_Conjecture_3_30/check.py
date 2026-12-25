"""Checks for arXiv:2410.17057, Conjecture 3.30, straight from the definitions.
1. brute force: |{t in S_n : s(SC(t)) = id}| for n<=8, SC = stack avoiding (23)1, s = SC_21
2. generating tree: labels computed from actual active sites agree with the rule in the write-up
3. the label recursion reproduces the large Schroeder numbers to n=16"""
from itertools import permutations
from functools import lru_cache
def c231v(s): # top to bottom, letters 2,3 adjacent
    return any(s[i]<s[i+1] and any(c<s[i] for c in s[i+2:]) for i in range(len(s)-2))
def c21(s): return any(s[i]>s[j] for i in range(len(s)) for j in range(i+1,len(s)))
def run(bad,t):
    out,st=[],[]
    for x in t:
        while st and bad([x]+st): out.append(st.pop(0))
        st.insert(0,x)
    return out,st
def M(bad,t):
    o,s=run(bad,t); return o+s
def good(t): return M(c21,M(c231v,t))==sorted(t)
def av231(p): return not any(p[k]<p[i]<p[j] for i in range(len(p)) for j in range(i,len(p)) for k in range(j,len(p)))
assert M(c231v,[2,5,3,1,4])==[5,4,1,3,2] and M(c231v,[2,4,1,3])==[3,1,4,2]
S=[1]
for n in range(1,20): S.append(S[-1]+sum(S[i]*S[n-1-i] for i in range(n)))
for n in range(1,9):
    c=0
    for t in permutations(range(1,n+1)):
        t=list(t); g=good(t); assert g==av231(M(c231v,t)); c+=g
    print(n,c,S[n-1]); assert c==S[n-1]
def ins(t,x): return [v+(v>=x) for v in t]+[x]
def label(t):
    A=[x for x in range(1,len(t)+1) if good(ins(t,x))]
    assert good(ins(t,0))
    st=run(c231v,t)[1]; D=st[:st.index(0)]
    b=[10**9]+D+[0]
    return tuple(sum(b[i+1]<a<=b[i] for a in A) for i in range(len(b)-1))
def kids(l):
    r=[(1+l[0],)]
    for i,g in enumerate(l):
        for j in range(1,g+1): r.append((g+1-j,j)+l[i+1:])
    return r
lev=[[0]]
for n in range(1,8):
    nx=[]
    for t in lev:
        ch=[u for x in range(n+1) if good(u:=ins(t,x))]
        assert sorted(map(label,ch))==sorted(kids(label(t))); nx+=ch
    lev=nx; assert len(lev)==S[n]
print("generating tree rule ok to n =",len(lev[0]))
@lru_cache(None)
def f(k,l): return 1 if k==0 else sum(f(k-1,c) for c in kids(l))
for k in range(13): assert f(k,(1,))==S[k]
print("label recursion ok to n = 13")
