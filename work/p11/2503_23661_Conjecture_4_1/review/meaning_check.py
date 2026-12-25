"""Independent check of the Lean definitions c, S of solution.lean (literal transcription).
 lit(): all permutations, exactly IsValid.  ins(): face-by-face insertion (Lemma 2.1 of the paper)."""
from itertools import permutations, product
def circ(p,q,r,s):
    return p<q<r<s or q<r<s<p or r<s<p<q or s<p<q<r
def lit(mu):
    n=len(mu); c=0
    for s in permutations(range(n+1)):
        if all((s[i+1]<s[i]) if (mu[i]=='M')==(i%2==0) else (s[i]<s[i+1]) for i in range(n)) and \
           not any(i%2==j%2 and circ(s[i],s[j],s[i+1],s[j+1]) for i in range(n) for j in range(n)):
            c+=1
    return c
def S(m,k): return ''.join('M' if (i//k)%2==0 else 'V' for i in range(m*k))
def ins(mu):
    # states: orders (left to right) of faces; extend by one face, walking until an arc of the same side blocks
    st={(0,)}
    for i,x in enumerate(mu):
        new=set(); left=(x=='M')==(i%2==0)
        for o in st:
            pos={f:p for p,f in enumerate(o)}; a=pos[i]
            arcs={}
            for j in range(i%2,i,2):
                arcs[pos[j]]=pos[j+1]; arcs[pos[j+1]]=pos[j]
            p=a
            while True:              # gap directly left (right) of position p is reachable
                new.add(o[:p]+(i+1,)+o[p:] if left else o[:p+1]+(i+1,)+o[p+1:])
                q=p-1 if left else p+1
                if q<0 or q>=len(o): break
                if q in arcs:
                    r=arcs[q]
                    if (r<q) if left else (r>q): p=r; continue   # jump over the arc
                    break                                           # enclosing arc
                p=q
        st=new
    return len(st)
print('fig 1: c(MMVV) =',lit('MMVV'))
for n in range(0,8):
    for mu in product('MV',repeat=n):
        assert lit(mu)==ins(mu),mu
print('lit==ins for all mu with n<=7 creases; c(empty)=',lit(''))
def lagr(d):
    r=[]
    while d: r.append(d[0]); d=[b-a for a,b in zip(d,d[1:])]
    return r
for m,K in ((1,12),(2,14),(3,12),(4,7)):
    v=[ins(S(m,k)) for k in range(1,K+1)]
    print(m,v,'| m-th differences:',end=' ')
    d=v
    for _ in range(m): d=[b-a for a,b in zip(d,d[1:])]
    print(d,'expected m^m =',m**m,flush=True)
