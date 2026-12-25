import itertools
from cover import *
def scenJ(D,J):
    for f in itertools.product(range(3),repeat=len(J)):
        for p in itertools.permutations(range(len(J))):
            q={};cur=60
            for i in p:
                cur+=10
                while cur%3!=f[i]: cur+=1
                q[J[i]]=cur
            m=cur+10
            while m%3!=2: m+=1
            yield D,q,m
def go(D,J,rer):
    S=[opts(*s) for s in scenJ(D,J)]
    if rer=='w': S=[frozenset(o for o in s if o[0] in '-w') for s in S]
    u=sum(not s for s in S)
    if u: print(D,J,rer,'uncovered',u,'/',len(S)); return
    st,c=cover(S,40); print(D,J,rer,st,len(c),c,flush=True)
if __name__=="__main__":
    for D,Js in [(4,[(1,2),(1,3),(1,2,3)]),(31,[(1,2),(1,30),(1,3),(1,2,30),(1,2,3)]),(7,[(1,2,3,6),(1,2,5,6),(1,3,4,6)]),(5,[(1,2),(1,3),(1,4),(1,2,3),(1,2,4)]),(32,[(1,31),(1,2,31),(1,2,3)])]:
        for J in Js:
            for r in ('w','all'): go(D,J,r)
