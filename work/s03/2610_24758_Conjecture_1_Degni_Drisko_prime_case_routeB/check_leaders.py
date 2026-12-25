# Independent test of the leader reformulation of Conjecture 1 (arXiv:2610.24758).
# M=2^p-1, sd(x)=min(x mod M, M - x mod M); s in [1,M) is a leader if s<=sd(2^i s) for all i.
# (A) least-rank first occurrences have ranks exactly {2s-1, 2s : s leader};
# (B) for consecutive leaders s<t, s xor (t-1) = 2^e - 1 for some e>=1 (equivalently the words at ranks 2s, 2t-1 differ in one bit).
import sys
def rk(x,n):
    r=p=0
    for i in range(n-1,-1,-1): p^=(x>>i)&1; r=2*r+p
    return r
def leaders(p):
    M=(1<<p)-1; out=[]
    for s in range(1,M//3+1,2):
        x=s; ok=True
        for _ in range(p-1):
            x=2*x
            if x>M: x-=M          # x<2M always
            if x<s or M-x<s: ok=False; break
        if ok: out.append(s)
    return out
def direct(n):
    M=(1<<n)-1
    return [r for r in range(1,1<<n) if (x:=r^(r>>1))!=M and
            all(rk(((x<<k)|(x>>(n-k)))&M,n)>=r for k in range(1,n))]
for p in (3,5,7,11,13,17,19,23):
    L=leaders(p)
    A=None
    if p<=17: A = direct(p)==sorted(v for s in L for v in (2*s-1,2*s))
    bad=0
    for s,t in zip(L,L[1:]):
        d=s^(t-1)
        if d==0 or d&(d+1): bad+=1
    cnt_ok = 2*len(L)==((1<<p)-2)//p
    print(p,"leaders",len(L),"count_ok",cnt_ok,"A",A,"failures of B",bad,flush=True)
# Composite n: (A) fails there, so (B) alone is NOT the adjacency statement; printed only for information.
for n in (9,15,21):
    L=leaders(n); print(n,"composite, failures of B",sum(1 for s,t in zip(L,L[1:]) if (d:=s^(t-1))==0 or d&(d+1)))
