# check of the recursive form used in the proof: states are lists, [] = END, start [0]
from trans import *
def DA(s):
    if len(s)<2: return []
    b,t=s[0],s[1:]; return ([(1,)+t,t] if b else [])+[(0,)+x for x in DA(t)]
def UA(s): return [(1,)+s,s]+[(0,)+x for x in DA(s)] if s else []
def inc(x): return (x[0]+1,)+x
def DB(s):
    if len(s)<2 or s[0]==0: return []
    d,t=s[0],s[1:]; return [(1,)+t,(0,)+t[1:]]+[inc(x) for x in DB((d-1,)+t[1:])]
def UB(s): return [(1,)+s,(0,)+s[1:]]+[inc(x) for x in DB(s)] if s else []
def M(s): return [s,s[1:]] if s else []
def ev(ops,w):
    v=Counter({(0,):1})
    for t in w:
        r=Counter()
        for s,m in v.items():
            for x in ops[t](s): r[x]+=m
        v=r
    return v[()]
for n in range(1,9):
    ok=True
    for w in product('MDU',repeat=n):
        a=ev({'M':M,'D':DA,'U':UA},w); b=ev({'M':M,'D':DB,'U':UB},w); c=run(stepA,w)['E']
        ok&= a==b==c
    print(n,ok)
