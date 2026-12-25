# list solutions (C,R) in Z/e with R not in {C,-C}; print classes
import sys
e=int(sys.argv[1])
neg=lambda x:(-x)%e
cls=[];seen=set()
for x in range(1,e):
    if x not in seen: cls.append((x,neg(x))); seen|={x,neg(x)}
C=[None]*e;R=[None]*e;C[0]=R[0]=True
def ok():
    for c in range(e):
        if not C[c]: continue
        for r in range(e):
            if not R[r]: continue
            s=(c+r)%e; d=(c-r)%e
            a= C[s] is not False and R[s] is not False
            b= C[d] is not False and R[neg(d)] is not False
            if not(a or b): return False
    return True
sols=[]
def rec(k):
    if not ok(): return
    if k==len(cls): sols.append((frozenset(i for i in range(e) if C[i]),frozenset(i for i in range(e) if R[i]))); return
    x,y=cls[k]
    if x==y: opts=[(0,0,0,0),(1,1,1,1)]
    else:
        ty=[(1,0),(0,1),(1,1)]
        opts=[(0,0,0,0)]+[a+b for a in ty for b in ty]
    for a,b,c,d in opts:
        C[x],C[y],R[x],R[y]=bool(a),bool(b),bool(c),bool(d); rec(k+1)
    C[x]=C[y]=R[x]=R[y]=None
rec(0)
def stab(S): return [g for g in range(e) if all((g+s)%e in S for s in S)]
for Cs,Rs in sols:
    if Rs==Cs or Rs=={neg(c) for c in Cs}: continue
    print(sorted(Cs),sorted(Rs),'|',len(Cs),len(Rs),'stab',stab(Cs),stab(Rs))
bad=0
for Cs,Rs in sols:
    nC={neg(c) for c in Cs}; nR={neg(c) for c in Rs}
    if not(Rs==Cs or Rs==nC or Cs==nC or Rs==nR): bad+=1; print("H1 FAIL",sorted(Cs),sorted(Rs))
print("e",e,"sols",len(sols),"H1 fails",bad)
