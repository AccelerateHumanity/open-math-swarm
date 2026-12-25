"""transfer systems agree on all type words, larger n (forward vectors)"""
from verify import *
N=13
def go(n,va,vb):
    if va[()]!=vb[()]: raise SystemExit(('MISMATCH',n))
    if n==N: return 1
    return 1+sum(go(n+1,run('A',t,va),run('B',t,vb)) for t in 'MDU')
N=10; print('words checked up to length',N,go(0,Counter({(0,):1}),Counter({(0,):1})))
