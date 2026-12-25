import sys
n=int(sys.argv[1])
# single-set solutions in Z/n with 0,1 in S, n-1 not in S; brute force by backtracking
S=[None]*n; S[0]=True; S[1]=True; S[n-1]=False
def ok():
    for x in range(n):
        if S[x]:
            for y in range(n):
                if S[y]:
                    if S[(x+y)%n] is False and (S[(x-y)%n] is False or S[(y-x)%n] is False): return False
    return True
out=[]
def rec(k):
    if not ok(): return
    while k<n and S[k] is not None: k+=1
    if k==n: out.append([i for i in range(n) if S[i]]); return
    for v in (True,False): S[k]=v; rec(k+1)
    S[k]=None
rec(2)
def stab(T): return [g for g in range(n) if all((g+t)%n in T for t in T)]
for T in out:
    Ts=set(T); A=[x for x in T if (-x)%n not in Ts]
    print(n, T, 'A',A,'stab',stab(Ts))
