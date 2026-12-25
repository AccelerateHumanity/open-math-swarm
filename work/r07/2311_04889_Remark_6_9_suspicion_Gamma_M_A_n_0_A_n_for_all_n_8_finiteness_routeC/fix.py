s=open('a.lean').read()
def rep(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a); s=s.replace(a,b)
rep("(∃ h k, Commute","(∃ h k : {h : H // orderOf h = 2}, Commute")
rep("(∃ h k l, Commute","(∃ h k l : {h : H // orderOf h = 2}, Commute")
i=s.index("    rw [eq_inv_mul_iff_mul_eq, ← mul_left_inj"); j=s.index("    have k3 : z x w * t a w"); s=s[:i]+s[j:]
rep("    rw [← mul_assoc, k3]\n","    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, k3]\n")
rep("intro m hm; simp [Perm.inv_eq_iff_eq, hx m hm]","intro m hm; exact Perm.inv_eq_iff_eq.2 (hx m hm).symm")
i=s.index("                rw [swap_comm i m, ← swap_mul"); j=s.index("sorry\n",i)+6
s=s[:i]+"                have k := Equiv.mul_swap_eq_swap_mul (swap i m) i a\n                rw [swap_apply_left, swap_apply_of_ne_of_ne (Ne.symm hai |>.symm) am] at k\n                rw [k, swap_comm a m]\n"+s[j:]
i=s.index("/-- `X ((a b)(c d))`. -/")
s=s[:i]+open('glue.txt').read()
open('b.lean','w').write(s)
