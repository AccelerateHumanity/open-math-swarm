import sympy,sys
def go(seed,incl,N):
    q=list(seed)
    while len(q)<N:
        k=len(q)-1
        S=sorted(set(q[i]-1 for i in range(k+(1 if incl else 0))))
        nxt=None
        for s in S:
            if sympy.isprime(q[k]+s): nxt=q[k]+s;break
        if nxt is None: return q,False
        q.append(nxt)
    return q,True
for incl in (False,True):
    q,ok=go([3,5],incl,20000)
    print(incl,len(q),ok,q[:15],q[-1])
