# closure: B grows by: x,y in B, x-y in F => x+y in B, F={±a,±b,±(a-b)} (+t's optionally). contradiction iff F meets B
import itertools,sys
from math import gcd
def closure(mods,a,b,useT,extra=False):
    red=lambda p:tuple(x%m for x,m in zip(p,mods))
    add=lambda p,q:red([x+y for x,y in zip(p,q)]); neg=lambda p:red([-x for x in p])
    z=(0,)*len(mods); d=add(a,neg(b)); s=add(a,b)
    F={a,neg(a),b,neg(b),d,neg(d)}
    if useT: F|={x for x in itertools.product(*map(range,mods)) if add(x,x)==z and x!=z}
    if z in F: return None
    B=set(); todo=[s,neg(s),add(s,a),neg(add(s,a)),add(s,b),neg(add(s,b)),z]
    while todo:
        x=todo.pop()
        if x in B: continue
        B.add(x)
        if x in F: return True
        for f in F:
            y=add(x,f)
            if y in B:
                r=add(x,y); todo+= [r,neg(r)]
    return False
def order(p,mods):
    k=1
    for x,m in zip(p,mods):
        o=m//gcd(x,m); k=k*o//gcd(k,o)
    return k
for mods in [(m,) for m in range(3,61)]+[(4,4),(2,4),(8,8),(3,12),(4,12),(12,12)]:
    G=list(itertools.product(*map(range,mods)));bad=[0,0];ex=[None,None];tot=0
    first=[p for p in G if len(mods)>1 or p[0]*0==0]
    for a in first:
        if len(mods)==1 and a[0] and mods[0]%a[0]: continue
        for b in G:
            for T in (0,1):
                r=closure(mods,a,b,T)
                if r is None: continue
                if T==0: tot+=1
                if r is False: bad[T]+=1; ex[T]=ex[T] or (a,b)
    if bad[0]: print(mods,tot,'open without t',bad[0],ex[0],'with t',bad[1],ex[1])
