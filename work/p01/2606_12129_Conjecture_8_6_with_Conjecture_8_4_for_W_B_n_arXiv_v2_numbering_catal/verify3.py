"""Recursion for word (i): F_j = s_K..s_1 s_0 s_1..s_{n-j}.  For w with a '-', the part of sort(w) in F_1 is
 all of s_K..s_0, then s_1..s_g, then s_{K+1}..s_{K+f}; the rest is sort(flat(w)) for (n-1,K).
 Every beta edge -+^h S -> S+^h - adds exactly one position. Also cross-check of rhombus counts with Glucose."""
from verify2 import *
def flat(a):
    q=a.rindex('-'); X=max(a.rfind('S'),q); L=list(a); L[q]='S'; L[X]='+'
    return ''.join(L[:-1])
for n in range(1,9):
    for K in range(n):
        Q=quotient(n,K); m=n-K; pi=words(n,m)[0]; S={a:sortset(w,pi) for a,w in Q.items()}
        S0={a:sortset(w,words(n-1,m-1)[0]) for a,w in quotient(n-1,K).items()} if m>1 else {'S'*K:frozenset()}
        l1=K+1+n-1
        for a in Q:
            if '-' not in a: continue
            q=a.rindex('-'); X=max(a.rfind('S'),q); gg=a[:q].count('S')
            f=a[:X].count('+')+a.count('-')-1
            first=set(range(K+1+gg))|set(range(2*K+1,2*K+1+f))
            b=flat(a); assert b.count('S')==K
            assert S[a]==frozenset(first|{l1+i for i in S0[b]}),(n,K,a)
        for a in Q:
            for i in range(n):
                j=i+1
                while j<n and a[j]=='+': j+=1
                if a[i]=='-' and j>i+1 and j<n and a[j]=='S':
                    b=a[:i]+'S'+a[i+1:j]+'-'+a[j+1:]
                    assert S[a]<S[b] and len(S[b])==len(S[a])+1
    print('recursion (i) n=%d ok'%n)
import verify; verify.Cadical153=Glucose4
print('Glucose counts',[len(G(n,t).solve()) for n,t in ((4,'A'),(3,'B'),(4,'B'))])
