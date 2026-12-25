import sympy as sp
from lor import Epoly, mono, partitions
from lorfail import hess_count
n=8
coef=Epoly((n,),(1,)*n); print("E = sum p_alpha, p-type multiplicities:",coef)
M=mono(coef,n); print("monomial coeffs:",{k:v for k,v in M.items() if len(k)<=3})
for N in (9,10,11):
    for beta in partitions(n-2):
        if len(beta)>N: continue
        ch,Q=hess_count(coef,n,N,beta)
        if ch>1: print(N,beta,ch,[sp.N(e,8) for e in Q.eigenvals()]); 
