# enumerate (C,R) with 0 in both, condition of Question 5.7, in Z/n1 x Z/n2..; no equal size assumption
import sys, itertools
mods=list(map(int,sys.argv[1].split('x')))
els=list(itertools.product(*[range(m) for m in mods])); idx={g:i for i,g in enumerate(els)}; n=len(els)
add=[[idx[tuple((a+b)%m for a,b,m in zip(g,h,mods))] for h in els] for g in els]
neg=[idx[tuple((-a)%m for a,m in zip(g,mods))] for g in els]
z=0
orbs=[];seen={z}
for i in range(n):
    if i not in seen: orbs.append((i,neg[i])); seen|={i,neg[i]}
C=[None]*n;R=[None]*n;C[z]=R[z]=True
def ok(c,r):
    s=add[c][r];d=add[c][neg[r]];d2=neg[d]
    a=not(C[s] is False or R[s] is False); b=not(C[d] is False or R[d2] is False)
    return a or b
def check():
    return all(ok(c,r) for c in range(n) if C[c] for r in range(n) if R[r])
sols=[]
def rec(k):
    if not check(): return
    if k==len(orbs):
        sols.append((frozenset(i for i in range(n) if C[i]),frozenset(i for i in range(n) if R[i])));return
    x,y=orbs[k]
    opts=[(0,0,0,0)]
    ty=[(1,1)] if x==y else [(1,0),(0,1),(1,1)]
    opts+=[a+b for a in ty for b in ty]
    for a,b,c,d in opts:
        C[x],C[y],R[x],R[y]=bool(a),bool(b),bool(c),bool(d); rec(k+1)
    C[x]=C[y]=R[x]=R[y]=None
rec(0)
def stab(S): return {g for g in range(n) if all(add[g][s] in S for s in S)}
print(mods,"solutions",len(sols))
f=lambda S:[els[i] if len(mods)>1 else i for i in sorted(S)]
for C_,R_ in sols:
    nC={neg[c] for c in C_}; nR={neg[c] for c in R_}
    if C_==R_ or C_==nR: 
        S=C_; A=S-nC
        if A and len(stab(C_))==1 and '-s' in sys.argv: print(' single',f(C_), 'A',f(A))
        if A and {add[a][neg[b]] for a in A for b in A}!=stab(S): print("COSET CLAIM FAILS",f(S),f(A))
        continue
    if len(C_)==len(R_): print("COUNTEREXAMPLE",f(C_),f(R_))
    if len(stab(C_)&stab(R_))==1:
        P=C_&R_;N=C_&nR;B=P&N&{neg[x] for x in P}
        print(" B",f(B),"P0",f(P-B),"N0",f(N-B), 'stabC',f(stab(C_)),'stabR',f(stab(R_)))
