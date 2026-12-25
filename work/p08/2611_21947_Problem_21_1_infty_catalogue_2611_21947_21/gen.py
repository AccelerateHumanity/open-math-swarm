import json,math
from fractions import Fraction as Fr
import sympy
from plan import H
import fin
J=json.load(open('flats.json')); W=json.load(open('will.json'))
def pack(l): return sum((x+2048)<<(12*i) for i,x in enumerate(l))
def build(m,r,B,t):
    n=m*r+B;a=[[0]*n for _ in range(n)];o=r*r*m
    for p in range(r):
        for q in range(r):
            for i in range(m):
                for j in range(m): a[p*m+i][q*m+j]=t[(p*r+q)*m+(i-j)%m]
        for b in range(B):
            for i in range(m): a[p*m+i][r*m+b]=t[o+p*B+b]; a[r*m+b][p*m+i]=t[o+r*B+p*B+b]
    for b in range(B):
        for c in range(B): a[r*m+b][r*m+c]=t[o+2*r*B+b*B+c]
    return a
S={2:[[1,1],[1,-1]],
3:build(3,1,0,[3,3,-1]),5:build(5,1,0,[1,1,1,1,-1]),6:build(5,1,1,[-1,-1,1,0,1,-1,-1,0]),
7:build(5,1,2,[int(x) for x in "0 1 -1 -1 1 1 -1 1 -1 1 1 1 1".split()]),
9:build(4,2,1,[int(x) for x in "1 -1 -1 -1 1 1 1 -1 1 1 1 -1 1 1 -1 1 -1 0 1 -1 -1".split()]),
10:build(5,2,0,[int(x) for x in "1 -1 1 1 1 -1 1 1 1 1 -1 1 1 1 1 -1 -1 -1 -1 1".split()]),
11:build(5,2,1,[int(x) for x in "1 1 -1 0 -1 -1 -1 -1 -1 1 0 -1 1 1 -1 1 -1 1 1 1 -1 -1 1 0 0".split()]),
13:build(13,1,0,[int(x) for x in "1 -1 -1 1 -1 1 1 1 1 1 -1 1 1".split()]),
15:build(13,1,2,[int(x) for x in "1 -1 1 0 1 -1 1 1 -1 -1 -1 -1 1 -1 1 1 -1 1 1 1 1".split()]),
17:build(8,2,1,[int(x) for x in "-1 1 1 1 -1 -1 -1 1 -1 1 1 1 1 -1 1 1 1 -1 -1 1 -1 -1 -1 -1 -1 1 -1 -1 -1 1 1 1 1 1 1 -1 1".split()])}
import itertools
def kmax(cols):
    import numpy as np
    n=len(cols);C=np.array(cols,dtype=np.int64); X=C[:1].copy()
    for c in C[1:]: X=np.concatenate([X+c,X-c])
    return int(np.abs(X).sum(1).max())
out=[];small={}
for n,A in S.items():
    B=sympy.Matrix(A).inv(); D=int(sympy.ilcm(*[x.q for x in B])); B=B*D
    cols=[[int(B[i,j]) for i in range(n)] for j in range(n)]
    K=kmax(cols); a=max(abs(x) for r in A for x in r); small[n]=Fr(a*K,D)
    print(n,a,K,D,float(small[n]),float(small[n])/n**.5)
    out.append(f"set_option maxRecDepth 100000 in\nlemma s{n} : Good {n} (({a} : ℕ) * ({K} : ℕ) / ({D} : ℕ)) :=\n  small {A}\n    {cols[0]}\n    {cols[1:]}\n    {a} {D} {K} (by decide) (by decide) rfl rfl (by decide) (by decide +kernel) (by decide +kernel)\n      (by decide +kernel)\n")
small[1]=Fr(1);small[4]=Fr(2);small[8]=Fr(17,6)
out.append("lemma s1 : Good 1 1 := had_one.fl.good' (by norm_num) (by norm_num) (by norm_num)\n")
# flats
need1=[19,23,25,27,29,31,33,35,37,41,45,49,51,53]
for n in need1:
    _,a,z,c=J["C%d"%n]
    out.append(f"lemma f{n} : Fl {n} (({c} : ℕ) / (({a} : ℕ) : ℝ) ^ 2) :=\n  circ1 (m := {n}) {pack(z[0])}\n    {a} {c} (by decide) (by decide +kernel) (by decide +kernel)\n")
flC={}
for n in fin.flat2:
    _,a,z,c=J["T%d"%n]; flC[n]=Fr(int(c),a*a)
    out.append(f"lemma f{n} : Fl {n} (({c} : ℕ) / (({a} : ℕ) : ℝ) ^ 2) :=\n  circ2 (m := {n//2}) {pack(z[0])}\n    {pack(z[1])}\n    {a} {c} (by decide) (by decide +kernel) (by decide +kernel)\n")
_,a,z,c=J["D21"]
import numpy as np
A=np.load("best_21.npy");A=A/abs(A).max();a=1000;Z=np.rint(A*a).astype(int);G=Z@Z.T;c=min(2*int(G[i,i])-int(abs(G[i]).sum()) for i in range(21))
out.append(f"lemma f21 : Fl 21 (({c} : ℕ) / (({a} : ℕ) : ℝ) ^ 2) :=\n  dense {[pack(map(int,r)) for r in Z]}\n    {a} {c} (by decide) (by decide +kernel) (by decide +kernel)\n")
for m in (13,23,25,29):
    out.append(f"lemma h{4*m} : Had {4*m} :=\n  williamson (m := {m}) ![{', '.join(str(pack(x)) for x in W[str(m)])}]\n    (by decide +kernel) (by decide +kernel)\n")
open('certs.txt','w').write("\n".join(out))
# ---- table
from fin import plan,val
from math import isqrt
lines=[];done=set()
def had(m):
    if m in done or m in(52,92,100,116): return f"h{m}"
    done.add(m); k,q=H[m]
    if k=='d':
        if m==4: lines.append("lemma h4 : Had 4 := had_one.double.double\n")
        else: had(q); lines.append(f"lemma h{m} : Had {m} := h{q}.double\n")
    else:
        lines.append(f"lemma h{m} : Had {m} :=\n  haveI : Fact (Nat.Prime {q}) := ⟨by norm_num⟩\n  {'paley1' if k=='p1' else 'paley2'} (p := {q}) (by norm_num)\n")
    return f"h{m}"
def flat(m,h):  # returns (term, c as Fraction)
    if h=='H': return f"{had(m)}.fl",Fr(m)
    if h=='conf': return f"(haveI : Fact (Nat.Prime {m-1}) := ⟨by norm_num⟩; conf (p := {m-1}) (by norm_num))",Fr(m-1)
    if h[0]=='T':
        n=int(h[1:])
        return (f"f{n}",flC[n]) if n==m else (f"f{n}.double",2*flC[n])
def leanq(n):
    p=plan[n]
    if p[0]=='comb':
        _,m,h,k=p; t,c=flat(m,h); kap=small[k]; ks=f"s{k}" if k not in(4,8) else ("s4" if k==4 else "s8")
        D=1000; q=Fr(math.ceil(D*m/math.sqrt(c))+0,D)
        while q*q*c<m*m: q+=Fr(1,D)
        assert (q+kap)**2<=Fr(81,64)*n,(n,p,float((q+kap)**2),81/64*n)
        return f"Fl.comb (m := {m}) (k := {k}) {t} ({q}) {ks} (by norm_num) (by norm_num) (by norm_num) (by norm_num)"
    h=p[0]
    if h=='H': return f"{had(n)}.q (by norm_num)"
    if h=='core': return f"{had(n+1)}.core (by norm_num)"
    if h=='s': return f"Q.of s{n} (by norm_num)"
    if h=='C' or h=='D': return f"f{n}.q (by norm_num) (by norm_num)"
    t,c=flat(n,h); return f"Fl.q (by norm_num) {t} (by norm_num)"
fin_l=[];n=1;branches=[]
lines.append("lemma s4 : Good 4 2 := h4.fl.good' (by norm_num) (by norm_num) (by norm_num)\n" if False else "")
had(4);had(8)
lines.append("lemma s4 : Good 4 2 := h4.fl.good' (by norm_num) (by norm_num) (by norm_num)\n")
lines.append("lemma s8 : Good 8 (17 / 6) := h8.fl.good' (by norm_num) (by norm_num) (by norm_num)\n")
body=[]; segs=[]
while n<1080:
    p=plan[n]
    if p[0]=='step' or (p[0]=='H' and plan.get(n+1,('',))==('step',n)):
        m=p[1] if p[0]=='step' else n; e=n
        while e+1<1080 and plan[e+1]==('step',m): e+=1
        segs.append((n,e,m)); had(m)
        n=e+1
    else:
        if p[0]=='core' and n<39: raise Exception(n)
        body.append(f"lemma q{n} : Q {n} := {leanq(n)}\n"); segs.append((n,n,None)); n+=1
mx=max(e-m for s,e,m in segs if m); print("max u",mx,"segs",len(segs))
sm="lemma smallQ : ∀ u, 1 ≤ u → u ≤ 15 → Q u := by\n  intro u h1 h2\n  interval_cases u\n"+"".join(f"  · exact q{i}\n" for i in range(1,16))
def tree(lo,hi,ind):  # segs[lo:hi]
    if hi-lo==1:
        a,b,m=segs[lo]
        if m is None: return f"{ind}· obtain rfl : n = {a} := by omega\n{ind}  exact q{a}\n"
        return f"{ind}· exact h{m}.range (by norm_num) smallQ (by omega) (by omega) (by omega)\n"
    mid=(lo+hi)//2; x=segs[mid][0]
    return f"{ind}· rcases Nat.lt_or_ge n {x} with h | h\n"+tree(lo,mid,ind+"  ")+tree(mid,hi,ind+"  ")
# split in chunks
chunks=[];cs=[];sz=24
for i in range(0,len(segs),sz):
    j=min(len(segs),i+sz);a=segs[i][0];b=segs[j-1][1]
    chunks.append(f"lemma r{i//sz} (n : ℕ) (h1 : {a} ≤ n) (h2 : n ≤ {b}) : Q n := by\n"+tree(i,j,"  ")); cs.append((a,b))
fs="lemma finiteQ : ∀ n, 1 ≤ n → n < 1080 → Q n := by\n  intro n h1 h2\n"
for i,(a,b) in enumerate(cs[:-1]): fs+=f"  by_cases c{i} : n ≤ {b}\n  · exact r{i} n (by omega) c{i}\n"
fs+=f"  exact r{len(cs)-1} n (by omega) (by omega)\n"
ks=sorted(H);ch=[1080]
while ch[-1]<2160: ch.append([m for m in ks if ch[-1]<m<=2160 and 20736*(m-ch[-1])<=289*ch[-1]][-1])
for m in ch[:-1]: had(m)
cv="lemma cover (x : ℕ) (h1 : 1080 ≤ x) (h2 : x < 2 * 1080) :\n    ∃ m, 0 < m ∧ Had m ∧ m ≤ x ∧ 20736 * (x + 1 - m) ≤ 289 * m := by\n"
for a,b in zip(ch,ch[1:-1]): cv+=f"  by_cases c{b} : x < {b}\n  · exact ⟨{a}, by norm_num, h{a}, by omega, by omega⟩\n"
cv+=f"  exact ⟨{ch[-2]}, by norm_num, h{ch[-2]}, by omega, by omega⟩\n"
end="""theorem solution : Statement := by
  refine ⟨?_, fun n hn => bmDist_le (induct (by norm_num) finiteQ cover n hn)⟩
  have : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)
  linarith
"""
open('table.txt','w').write("\n".join([l for l in lines if l]+body+[sm]+chunks+[fs,cv,end]))
