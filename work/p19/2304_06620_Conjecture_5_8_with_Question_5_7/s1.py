from math import gcd
def stab(S,e):
    return [h for h in range(e) if all((s+h)%e in S for s in S)]
for e in range(2,17):
    for m in range(1,1<<e,1):
        if not m&1: continue
        ok=True;S=[i for i in range(e) if m>>i&1]
        for x in S:
            for y in S:
                if not (m>>((x+y)%e)&1 or m>>((x-y)%e)&1): ok=False;break
            if not ok:break
        if not ok: continue
        T=[s for s in S if m>>((-s)%e)&1]
        if len(T)<len(S):
            print(e,S,"T",T,"stab",stab(set(S),e))
