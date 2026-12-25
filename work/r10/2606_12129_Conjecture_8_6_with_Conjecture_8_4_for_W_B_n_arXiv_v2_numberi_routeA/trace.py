import sys
from step import *
from collections import deque
def fmt(e): return ''.join(f'{a:+d}' for a in e[0])+' > '+''.join(f'{a:+d}' for a in e[1])
class Prop:
    def __init__(s,M,facts):
        s.M=M; s.val={}; s.why={}; s.q=deque()
        for e in M.var:
            if is_weak(M.n,*e): s.val[e]=1; s.why[e]=('weak',)
        for e in facts: s.val[e]=0; s.why[e]=('hyp',)
    def run(s,e0):
        val=dict(s.val); why=dict(s.why); order=[]
        n=s.M.n
        def rules(u,a,b,up):
            M=s.M
            E=(lambda p,q:(p,q)) if up else (lambda p,q:(q,p)); U=M.up if up else M.dn
            c=[x for x in U[a] if x in set(U[b])]
            return E(u,a),E(u,b),[(E(a,x),E(b,x)) for x in c]
        def setv(e,v,r):
            if e in val: 
                if val[e]!=v: return ('contra',e,v,r)
                return None
            val[e]=v; why[e]=r; Q.append(e)
        Q=deque(); 
        x=setv(e0,1,('assume',))
        if x: return x,why,val
        def check(u,a,b,up):
            ea,eb,cs=rules(u,a,b,up)
            alive=[c for c in cs if val.get(c[0])!=0 and val.get(c[1])!=0]
            full=[c for c in cs if val.get(c[0])==1 and val.get(c[1])==1]
            A,B=val.get(ea),val.get(eb)
            dead=[c[0] if val.get(c[0])==0 else c[1] for c in cs if c not in alive]
            if A==1 and B==1:
                if not alive: return ('contra-nocover',ea,eb,dead)
                if len(alive)==1:
                    for e in alive[0]:
                        r=setv(e,1,('join',ea,eb,*dead))
                        if r: return r
                if len(full)>=1:
                    for c in alive:
                        if c!=full[0]:
                            for i in (0,1):
                                if val.get(c[i])==1:
                                    r=setv(c[1-i],0,('twojoins',ea,eb,*full[0],c[i]))
                                    if r: return r
                            if val.get(c[0])==1 and val.get(c[1])==1: return ('contra2',ea,eb)
            elif not alive or len(full)>1:
                rr=('nojoin',*(dead if not alive else full[0]+full[1]))
                if A==1: return setv(eb,0,rr+(ea,))
                if B==1: return setv(ea,0,rr+(eb,))
        while Q:
            v,w=Q.popleft(); M=s.M
            for b in M.up[v]:
                if b!=w:
                    r=check(v,w,b,True)
                    if r: return r,why,val
            for b in M.dn[w]:
                if b!=v:
                    r=check(w,v,b,False)
                    if r: return r,why,val
            # edge as upper part: v covers u, w is candidate cover of v
            for u in M.dn[v]:
                for b in M.up[u]:
                    if b!=v and w in M.up[b]:
                        r=check(u,v,b,True)
                        if r: return r,why,val
            for u in M.up[w]:
                for b in M.dn[u]:
                    if b!=w and v in M.dn[b]:
                        r=check(u,w,b,False)
                        if r: return r,why,val
        return None,why,val
    def show(s,e0):
        r,why,val=s.run(e0)
        if r is None: print(fmt(e0),'NO CONTRADICTION'); return None
        seen=[];S=set()
        def go(e):
            if e in S: return
            S.add(e)
            for x in why[e][1:]: go(x)
            if why[e][0]!='weak': seen.append(e)
        if r[0]=='contra':
            go(r[1]); 
            for x in r[3][1:]: go(x)
        else:
            def rec(t):
                for x in t:
                    if isinstance(x,tuple) and len(x)==2 and x in s.M.var: go(x)
                    elif isinstance(x,(tuple,list)): rec(x)
            rec(r[1:])
        return r,seen,why,val
    def pr(s,e0):
        t=s.show(e0)
        if not t: return
        r,seen,why,val=t
        print('=== ',fmt(e0),'steps',len(seen))
        for e in seen: print('  ',val[e],fmt(e),why[e][0],[fmt(x) for x in why[e][1:]])
        print('   END',r[0],[fmt(x) if x in s.M.var else x for x in r[1:3]] )
        if r[0]=='contra': print('      ',r[3][0],[fmt(x) for x in r[3][1:]])
if __name__=='__main__':
    n,k=int(sys.argv[1]),int(sys.argv[2]); M=Model(n)
    V=[e for e in M.var if violating(n,k,*e)]
    P=Prop(M,[e for e in V if e[0][0]==e[1][0]])
    import re
    T=[e for e in V if [i for i in range(n) if e[0][i]!=e[1][i]]==[0,2] and e[0][0]==e[1][2]]
    res=[]
    for e in T:
        t=P.show(e); res.append((len(t[1]) if t else None,e))
    res.sort()
    print([ (r,fmt(e)) for r,e in res])
    P.pr(res[-1][1]); P.pr(res[len(res)//2][1])
