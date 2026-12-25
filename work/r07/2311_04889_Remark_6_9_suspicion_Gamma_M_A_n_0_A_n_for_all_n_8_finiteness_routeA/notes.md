# Notes (routeA) - direct proof for all n>=8, no computation; Lean being written by routeA
1. For transposition s, fix s0, pick transposition f disjoint from s,s0; g(s)=X(s f)X(f s0). Independent of f (n>=8), and X(s t)=g(s)g(t)^-1 for disjoint s,t.
2. In Perm(Gamma x {0,1}) put T_s:(x,0)->(g_s^-1 x,1),(x,1)->(g_s x,0). T_s^2=1, disjoint commute, T_ab T_cd T_ac T_bd T_ad T_bc=1.
3. These relations force T_ab T_bc T_ab = T_ac (n>=6), so words in T trivial in S_n are trivial; T_sT_t acts on (x,0) as X(st).
