# mirror of the rotation system in draft.lean; checks f(E)=p (cellular torus embedding, genus 1)
import itertools, random
def run(p,q,A):
    def vert(d):
        (k,i),b=d
        return ((i+1)%p if k==0 else (i+q)%p) if b else i
    def rot(d):
        v=vert(d); (k,i),b=d
        if (k,b)==(0,False): return ((1,v),False)
        if (k,b)==(1,False): return ((0,(v-1)%p),True)
        if (k,b)==(0,True): return ((1,(v-q)%p),True)
        return ((0,v),False)
    def rotA(d):
        x=rot(d)
        for _ in range(3):
            if x[0] in A: return x
            x=rot(x)
        return d
    darts=[(e,b) for e in A for b in (False,True)]
    seen=set(); f=0
    for d in darts:
        if d in seen: continue
        f+=1; x=d
        while x not in seen:
            seen.add(x); x=rotA((x[0], not x[1]))
    iso=sum(1 for v in range(p) if all(vert(d)!=v for d in darts))
    return f+iso
for p,q in [(5,2),(7,3),(11,4),(13,5),(9,2)]:
    E=[(k,i) for k in (0,1) for i in range(p)]
    print(p,q,run(p,q,set(E)), run(p,q,{(0,i) for i in range(p)}))
