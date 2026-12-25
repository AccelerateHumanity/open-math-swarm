# Generates solution.lean: general lemmas (header.lean) + per-case lemmas from families.py + finite witnesses.
from math import gcd
from families import FAM, famdata, witness_check
def search(a,b):
    f=a*b-a-b
    for m in range(1,8):
        for u in range(b):
            for v in range(a):
                if (m-1)*a*b+a*u+b*v>=4*f and witness_check(a,b,m,u,v): return (m,u,v)
def finite_bullets(a,blo,bhi,indent):
    out=[]
    for b in range(blo,bhi):
        if gcd(a,b)!=1:
            out.append(indent+"· exact absurd hc (by decide)")
        else:
            m,u,v=search(a,b)
            out.append(indent+f"· exact wit {a} {b} {m} {u} {v} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)")
    return out
L=[open("header.lean").read()]
for a in range(3,15):
    m,v,ps,c,Lm=famdata(a)
    s=[f"lemma caseA{a} (b : ℕ) (hab : {a} < b) (hc : Nat.Coprime {a} b) : Good {a} b := by",
       f"  by_cases hb : {Lm} ≤ b",
       f"  · apply wit {a} b {m} ({c} * b % {Lm}) {v} hc (by omega) (by omega) (by omega) (by omega)",
       "    intro k hk", "    interval_cases k"]
    for k,p in enumerate(ps):
        assert (v+(m-1-k)*a)%p==0 and (c+k)%p==0
        s.append(f"    · exact gcd_ne_one_of_dvd {p} (by norm_num) (by omega) (by norm_num)")
    s.append(f"  · have hb' : b < {Lm} := by omega")
    s.append("    interval_cases b")
    s+=finite_bullets(a,a+1,Lm,"    ")
    L.append("\n".join(s)+"\n")
s=["lemma caseMid (a b : ℕ) (ha : 15 ≤ a) (hab : a < b) (hb : b < 25) (hc : Nat.Coprime a b) :",
   "    Good a b := by","  have ha' : a < 24 := by omega","  interval_cases a"]
for a in range(15,24):
    s.append("  · interval_cases b")
    s+=finite_bullets(a,a+1,25,"    ")
L.append("\n".join(s)+"\n")
L.append(open("footer.lean").read())
open("solution.lean","w").write("\n".join(L))
