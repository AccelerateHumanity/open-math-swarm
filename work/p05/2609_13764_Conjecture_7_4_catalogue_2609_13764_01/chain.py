# chain rules: doubling x -> x x+ , partners shifted along an increasing-value chain last = y0<y1<...<yk=m (gap after y_i gets y_{i-1}+)
from itertools import permutations,combinations
from stats_lib import avoids,J
def chain(p,ys):
    r=list(p[:-1]); 
    for a,b in zip(ys,ys[1:]): r[p.index(b)]=a
    return r
def rl(p):
    o=[];
    for x in reversed(p):
        if not o or x>o[-1]: o.append(x)
    return o
for m in range(3,8):
    N=0;c=dict(rl_chain=0,any_chain=0,any_chain_all=0,rl_all=0,sub_rl=0);ex={};T=0
    for p in permutations(range(1,m+1)):
        T+=1;a=avoids(p);N+=a
        v=p[-1]; g=avoids(J(p,chain(p,rl(p))));c['rl_all']+=g
        def ex_chain(S):
            if v==m: return avoids(J(p,list(p[:-1])))
            S=[x for x in S if v<x<m]
            return any(avoids(J(p,chain(p,[v]+list(t)+[m]))) for k in range(len(S)+1) for t in combinations(S,k))
        an=ex_chain(range(1,m+1));c['any_chain_all']+=an
        if a:
            c['rl_chain']+=g;c['any_chain']+=an;s=ex_chain(rl(p));c['sub_rl']+=s
            if not an: ex.setdefault('any',p)
            if not g: ex.setdefault('rl',p)
            if not s: ex.setdefault('sub',p)
    print(m,'all',T,'avoiders',N,c,ex,flush=True)
