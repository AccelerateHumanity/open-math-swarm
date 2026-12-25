# m=2 mod 3. concrete integer representation: D, p1..pk > D, m; edges a<b. formulas cond_a, cond_b as in the write-up
import itertools
from ortools.sat.python import cp_model
m3=2
def CA(x,a,b,m): return (x<=a and (x-a-1)%3==0) or (a<x<=b and (x-a)%3==0) or (x>b and (x-a-1-m)%3==0)
def CB(y,a,b,m): return (y<=a and (y-a-m)%3==0) or (a<y<=b and (y-b-1)%3==0) or (y>b and (y-b)%3==0)
def scen(k,Dr):
    D=k+1 if Dr is None else 30+Dr
    for f in itertools.product(range(3),repeat=k):
        for p in itertools.permutations(range(1,k+1)):
            q={};cur=60
            for j in p:
                cur+=10
                while cur%3!=f[j-1]: cur+=1
                q[j]=cur
            m=cur+10
            while m%3!=m3: m+=1
            yield D,q,m
def opts(D,q,m,reroutes=True):
    """names of successful options"""
    k=len(q); names={0:'0',D:'D'}
    for j in q: names[j]=str(j); names[q[j]]='p%d'%j
    out=set()
    for rr in (['-','w']+[str(j) for j in q] if reroutes else ['-']):
        if rr=='-': mp=lambda x:x
        else:
            s,t=(0,D) if rr=='w' else (int(rr),q[int(rr)]); mp=lambda x:s+t-x if s<=x<=t else x
        vis={}
        nm={}
        for x in names: nm[mp(x)]=names[x]
        cls=lambda n: 'w' if n in('0','D') else n.strip('p')
        for x in nm: vis.setdefault(cls(nm[x]),[]).append(x)
        ed={}
        for x in nm:
            for e in (x-1,x):
                e%=m
                ends=[cls(nm[z%m]) for z in (e,e+1) if z%m in nm]
                lab='|'.join(nm[z%m] if z%m in nm else '*' for z in (e,e+1)); ed[e]=(lab,ends)
        for a,b in itertools.combinations(sorted(ed),2):
            if (b-a-2*m)%3: continue
            if any(CA(x,a,b,m) for c in ed[a][1] for x in vis[c]) and any(CB(y,a,b,m) for c in ed[b][1] for y in vis[c]):
                out.add((rr,ed[a][0],ed[b][0]))
    return out
def cover(S,tl=60):
    U=sorted(set().union(*S)); M=cp_model.CpModel(); v={u:M.NewBoolVar(str(u)) for u in U}
    for s in S: M.AddBoolOr([v[u] for u in s])
    M.Minimize(sum(v.values())+3*0); sv=cp_model.CpSolver(); sv.parameters.max_time_in_seconds=tl; sv.parameters.num_workers=2
    r=sv.Solve(M); return sv.StatusName(r),[u for u in U if sv.Value(v[u])]
if __name__=="__main__":
    for nm,sc in [('D=3',list(scen(2,None)))]+[('D=%d mod 3'%r,list(scen(3,r))) for r in range(3)]+[('all D>=4',[s for r in range(3) for s in scen(3,r)])]:
        S=[opts(*s) for s in sc]; print(nm,len(S),'uncovered',sum(not s for s in S))
        S1=[frozenset(o for o in s if o[0] in '-w') for s in S]; print(' w only uncovered',sum(not s for s in S1))
        if not all(S1): S1=[s1 or s for s1,s in zip(S1,S)]
        if all(S1): st,c=cover(S1); print(' ',st,len(c),c,flush=True)
