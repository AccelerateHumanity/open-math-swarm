# generates the Lean lemma `grid` (Theorem 5 of the paper for d=2) with explicit linear combinations over Q(w)
import itertools
from fractions import Fraction as Fr
class Q:  # a+b w, w^2=-1-w
    def __init__(s,a,b=0): s.a=Fr(a);s.b=Fr(b)
    def __add__(s,o): return Q(s.a+o.a,s.b+o.b)
    def __sub__(s,o): return Q(s.a-o.a,s.b-o.b)
    def __mul__(s,o): return Q(s.a*o.a-s.b*o.b,s.a*o.b+s.b*o.a-s.b*o.b)
    def inv(s):
        n=s.a*s.a-s.a*s.b+s.b*s.b; return Q((s.a-s.b)/n,-s.b/n)
    def z(s): return s.a==0 and s.b==0
    def __str__(s): return f"({s.a}+({s.b})*w)"
O=Q(1);w=Q(0,1);w2=Q(-1,-1);Z=Q(0)
def vec(d):
    v=[Z]*9
    for (a,b),c in d.items(): v[3*a+b]=c
    return v
def row(b,s): c=[O,w,w2] if s else [O,w2,w]; return vec({(a,b):c[a] for a in range(3)})
def col(a,s): c=[O,w,w2] if s else [O,w2,w]; return vec({(a,b):c[b] for b in range(3)})
R0=vec({**{(1,b):O for b in range(3)},**{(0,b):Q(-1) for b in range(3)}})
C0=vec({**{(a,1):O for a in range(3)},**{(a,0):Q(-1) for a in range(3)}})
def solve(eqs,t):
    n=len(eqs); M=[[eqs[j][i] for j in range(n)]+[t[i]] for i in range(9)]
    piv=[];r=0
    for c in range(n):
        p=next((i for i in range(r,9) if not M[i][c].z()),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]; iv=M[r][c].inv(); M[r]=[x*iv for x in M[r]]
        for i in range(9):
            if i!=r and not M[i][c].z():
                f=M[i][c]; M[i]=[x-f*y for x,y in zip(M[i],M[r])]
        piv.append(c);r+=1
    if any(not M[i][n].z() for i in range(r,9)): return None
    x=[Z]*n
    for i,c in enumerate(piv): x[c]=M[i][n]
    return x
def coinc(eqs,names):
    for u in range(9):
        for v in range(u+1,9):
            t=[Z]*9;t[u]=O;t[v]=Q(-1)
            x=solve(eqs,t)
            if x:
                # residual coefficient of w^2+w+1
                res=[sum((e[i].b*c.b for e,c in zip(eqs,x)),Fr(0)) for i in range(9)]
                s=" + ".join(f"{c}*{n}" for c,n in zip(x,names) if not c.z())
                m=" + ".join(f"({-r})*z {i//3} {i%3}" for i,r in enumerate(res) if r!=0) or "0"
                return u,v,f"exact absurd (hi {u//3} {u%3} {v//3} {v%3} (by linear_combination {s} + ({m})*hw)) (by decide)"
    return None
out=[]
for pat in itertools.product((1,0),repeat=6):
    eqs=[row(b,pat[b]) for b in range(3)]+[col(a,pat[3+a]) for a in range(3)]
    names=["r0","r1","r2","c0","c1","c2"]
    k=coinc(eqs,names)
    uni=len(set(pat[:3]))==1 and len(set(pat[3:]))==1
    assert (k is None)==uni
    if k: out.append("  · "+k[2]); continue
    k=coinc(eqs+[R0,C0],names+["R","C"]); assert k
    p,q=("w","(-1-w)") if pat[0] else ("(-1-w)","w")
    p2,q2=("w","(-1-w)") if pat[3] else ("(-1-w)","w")
    f1="unit_tri" if pat[3] else "unit_tri'"
    f2="unit_tri" if pat[0] else "unit_tri'"
    out.append(f"""  · rcases {f1} hw hn (u 0) (u 1) (u 2) (by linear_combination c1 - c0) with R | ⟨R, R'⟩
    · rcases {f2} hw hn (t 0) (t 1) (t 2) (by linear_combination r1 - r0) with C | ⟨C, C'⟩
      · {k[2]}
      · exact add_of_cols z (by linear_combination C) (by linear_combination C + C') ({'col2 hw' if pat[3] else "col2' hw"} z c0 c1 c2)
    · exact add_of_rows z (by linear_combination R) (by linear_combination R + R') ({'row2 hw' if pat[0] else "row2' hw"} z r0 r1 r2)""")
print("""
/-! ## Theorem 5: faithful realizations are Minkowski sums -/

lemma unit_tri {w : ℂ} (hw : w ^ 2 + w + 1 = 0) (hn : star w = -1 - w) {a b c : ℂ}
    (ha : a * star a = 1) (hb : b * star b = 1) (hc : c * star c = 1)
    (h : a + w * b + (-1 - w) * c = 0) : a + b + c = 0 ∨ a - b = 0 ∧ b - c = 0 := by
  have h' : star a + (-1 - w) * star b + w * star c = 0 := by
    have := congrArg star h
    simp only [star_add, star_mul', star_sub, star_neg, star_one, star_zero, hn] at this
    linear_combination this
  have h2 : b * c + (-1 - w) * a * c + w * a * b = 0 := by
    linear_combination a * b * c * h' - b * c * ha - (-1 - w) * a * c * hb - w * a * b * hc
  have h3 : (b - c) * (b - (-1 - w) * c) = 0 := by
    have : (-1 - w) * ((b - c) * (b - (-1 - w) * c)) = 0 := by
      linear_combination (-1 : ℂ) * h2 + ((-1 - w) * c + w * b) * h + (b ^ 2 - b ^ 2 * w - b * c + 2 * b * c * w + c ^ 2 - c ^ 2 * w - 0) * 0 * hw + (SPARE) * hw
    rcases mul_eq_zero.1 this with h | h
    · exfalso
      have e : w = -1 := by linear_combination -h
      rw [e] at hw; norm_num at hw
    · exact h
  rcases mul_eq_zero.1 h3 with h4 | h4
  · right
    exact ⟨by linear_combination h - (-1 - w) * (-1 : ℂ) * h4 * 1 + 0 * h4, h4⟩
  · left
    linear_combination h + (1 - w) * h4 + c * (SPARE2) * hw
""" if 0 else "")
print("lemma grid {w : ℂ} (hw : w ^ 2 + w + 1 = 0) (hn : star w = -1 - w) (z : Fin 3 → Fin 3 → ℂ)")
print("""    (hi : ∀ a b c d, z a b = z c d → a = c ∧ b = d)
    (u : ∀ b, (z 1 b - z 0 b) * star (z 1 b - z 0 b) = 1)
    (t : ∀ a, (z a 1 - z a 0) * star (z a 1 - z a 0) = 1)
    (hr : ∀ b, z 0 b + w * z 1 b + (-1 - w) * z 2 b = 0 ∨ z 0 b + (-1 - w) * z 1 b + w * z 2 b = 0)
    (hc : ∀ a, z a 0 + w * z a 1 + (-1 - w) * z a 2 = 0 ∨ z a 0 + (-1 - w) * z a 1 + w * z a 2 = 0) :
    ∀ a b, z a b = z a 0 + z 0 b - z 0 0 := by
  rcases hr 0 with r0 | r0 <;> rcases hr 1 with r1 | r1 <;> rcases hr 2 with r2 | r2 <;>
  rcases hc 0 with c0 | c0 <;> rcases hc 1 with c1 | c1 <;> rcases hc 2 with c2 | c2""")
print("\n".join(out))
