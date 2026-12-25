# Literal transcription of Swarm.des / APlus / AMinus, compared with the paper's Theorem 1.1
# and with exact real-root counting (Sturm) for small n.
from itertools import permutations
from math import comb
import sympy as sp
t=sp.symbols('t')
def des(w):
    n=len(w)
    return sum(1 for i in range(n) if any(j==i+1 and w[j]<w[i] for j in range(n)))
def sign(w):
    s=1
    for i in range(len(w)):
        for j in range(i+1,len(w)):
            if w[i]>w[j]: s=-s
    return s
def thm(n,e):
    h=(n+1)//2
    return [sum((-1)**i*comb(n+1,i)*((k-i)**n+e*(k-i)**h) for i in range(k+1))//2 for k in range(n+2)]
for n in range(1,9):
    c={1:[0]*(n+2),-1:[0]*(n+2)}
    for w in permutations(range(n)): c[sign(w)][des(w)+1]+=1
    for e in (1,-1):
        print(n,e,c[e],'Thm1.1 agrees:',c[e]==thm(n,e))
def realrooted(c):
    p=sp.Poly(c[::-1],t)
    return sum(sp.Poly(f,t).count_roots()*m for f,m in p.factor_list()[1])==p.degree()
for n in range(1,31):
    for e in (1,-1):
        if (n,e)==(1,-1): continue
        assert realrooted(thm(n,e)),(n,e)
print('all roots real for n<=30')
