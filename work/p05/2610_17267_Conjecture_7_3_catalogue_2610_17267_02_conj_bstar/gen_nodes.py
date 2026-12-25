from math import gcd
a=1939938
N1=148826203
N2=9699690*(16*2**15+2)
M1=-(-N1//5); M2=N2//5+1
def pf_mult(x):
    r=[];d=2
    while d*d<=x:
        while x%d==0: r.append(d); x//=d
        d+=1
    if x>1: r.append(x)
    return r
KK={}
def first(lo,P,s):
    j=(lo+P-1)//P
    for i in range(5):
        if (P*(j+i))%5==s:
            KK[(lo,P,s)]=i
            return P*(j+i)
    return None
out=[]; cnt=[0]
def node(kind,P,s,lo,hi):
    cnt[0]+=1
    name=f"{kind}{cnt[0]}"
    lo2=first(lo,P,s)
    if kind=="A":
        hdr=f"lemma {name} (n : ℕ) (h5 : n % 5 = {s}) (hP : {P} ∣ n) (hlo : {lo} ≤ n) (hhi : n < {hi}) :\n    IsRep 1939938 5 n := by\n"
        var="n"
    else:
        hdr=f"lemma {name} (n : ℕ) (h5 : n % 5 = {s}) (hP : {P} ∣ n) (hlo : {lo} ≤ n) (hhi : n < {hi}) :\n    IsRep 1939938 5 (5 * n) := by\n"
        var="n"
    if lo2 is None:
        assert P%5==0 and s!=0
        out.append(hdr+"  exfalso\n  have h5' : 5 ∣ n := dvd_trans (by norm_num) hP\n  clear hP\n  omega\n")
        return name
    k=KK[(lo,P,s)]
    lob=f"lo_le {P} {lo} {lo2} n {s} (by norm_num) hP h5 hlo {k} (by decide) (by norm_num)"
    if lo2>=hi:
        out.append(hdr+f"  exfalso\n  have hlo2 := {lob}\n  clear hP\n  omega\n")
        return name
    X=lo2//a
    if kind=="A":
        r=(2*s)%5; x=r if r>0 else 5
        while x<=X and gcd(x,P)!=1: x+=5
    else:
        bad=(2*s)%5; x=1
        while x<=X and (gcd(x,P)!=1 or x%5==bad): x+=1
    assert x<=X, (kind,P,s,lo2)
    fs=pf_mult(x); ds=sorted(set(fs))
    kids=[]
    for q in ds:
        kids.append((q,node(kind,P*q,s,lo2,hi)))
    body=hdr+f"  have hlo2 : {lo2} ≤ n := {lob}\n"
    body+=f"  by_cases hc : Nat.Coprime {x} n\n"
    if kind=="A":
        body+=f"  · exact rep1 n {x} hc (by clear hP; omega) (by clear hP; omega)\n"
    else:
        body+=f"  · exact rep5 n {x} hc (by clear hP; omega) (by clear hP; omega)\n"
    body+="  · obtain ⟨q, hq, hqx, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc\n"
    fs=ds
    L="["+", ".join(map(str,fs))+"]"
    body+=f"    have hmem := prime_mem q hq {L} (by norm_num) {x} (by norm_num) hqx\n"
    if not ds:
        body+="    simp at hmem\n"
    else:
        body+="    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem\n"
        body+="    rcases hmem with "+" | ".join(["rfl"]*len(fs))+"\n" if len(fs)>1 else "    subst hmem\n"
        # with multiplicity duplicates, cases repeated
        for q in fs:
            kn=dict(kids)[q]
            body+=f"    · exact {kn} n h5 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hP hqn) hlo2 hhi\n" if len(fs)>1 else f"    exact {kn} n h5 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hP hqn) hlo2 hhi\n"
    out.append(body)
    return name
rootsA={s:node("A",1,s,N1,N2) for s in range(1,5)}
rootsB={s:node("B",1,s,M1,M2) for s in range(0,5)}
txt="\n".join(out)
txt+=f"""
lemma rep_mid (n : ℕ) (h1 : {N1} ≤ n) (h2 : n < {N2}) : IsRep 1939938 5 n := by
  have h5 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h5 with h | h | h | h | h
  · obtain ⟨m, rfl⟩ : 5 ∣ n := Nat.dvd_of_mod_eq_zero h
    have hm : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
    rcases hm with hm | hm | hm | hm | hm
"""
for s in range(5):
    txt+=f"    · exact {rootsB[s]} m hm (one_dvd m) (by omega) (by omega)\n"
for s in range(1,5):
    txt+=f"  · exact {rootsA[s]} n h (one_dvd n) h1 h2\n"
open("nodes.lean","w").write(txt)
print(cnt[0])
