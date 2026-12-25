"""usage: patch.py IN LIMIT OUT. Replace the single kernel check by many small ones: the partitions of 32 are split by
their largest parts into families (prefix, rest n, bound m) with at most LIMIT members."""
import re,sys
s=open(sys.argv[1]).read(); LIM=int(sys.argv[2])
i=s.index('set_option maxRecDepth 100000 in\n/-- One set'); j=s.index('lemma T_CPET')
c=[int(x) for x in re.findall(r'\d+',s[s.index('def certs',i):s.index(']',s.index('def certs',i))])]
def parts(n,m):
    if n==0: yield []; return
    for a in range(1,min(n,m)+1):
        for r in parts(n-a,a): yield [a]+r
cut={tuple(p):x for p,x in zip(parts(32,32),c)}; assert len(cut)==8349==len(c)
o='''/-- The first `k` digits of `N` in base `2 ^ 32`. -/
def digits32 : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, N => N % 4294967296 :: digits32 k (N / 4294967296)

/-- Every nonincreasing list that starts with `pre`, followed by positive parts at most `m` with
sum `n`, is the type of the partition obtained from some set of cut edges. -/
def Good (pre : List ℕ) (n m : ℕ) : Prop :=
  ∀ l : List ℕ, l.sum = n → (∀ x ∈ l, 0 < x ∧ x ≤ m) → l.Pairwise (· ≥ ·) →
    ∃ c, typeOf c = pre ++ l

/-- A finite check of `Good`: the digits of `code` are sets of cut edges, one for each list, in the
order of `allParts`. -/
lemma good_of_check {pre : List ℕ} {n m k code : ℕ}
    (h : ((allParts n n m).map (pre ++ ·) == (digits32 k code).map typeOf) = true) :
    Good pre n m := by
  intro l hs hm hp
  have h1 : pre ++ l ∈ (allParts n n m).map (pre ++ ·) := by
    refine List.mem_map_of_mem ?_
    have := mem_allParts l n m hs.le hm hp
    rwa [hs] at this
  rw [eq_of_beq h, List.mem_map] at h1
  obtain ⟨c, -, hc⟩ := h1
  exact ⟨c, hc⟩

/-- Either no part equals `m + 1`, or the first one does. -/
lemma good_split {pre : List ℕ} {n m : ℕ} (h1 : Good pre (n + (m + 1)) m)
    (h2 : Good (pre ++ [m + 1]) n (m + 1)) : Good pre (n + (m + 1)) (m + 1) := by
  intro l hs hm hp
  rcases l with _ | ⟨a, l⟩
  · simp at hs
  · obtain ⟨ha, ham⟩ := hm a (by simp)
    rw [List.pairwise_cons] at hp
    rw [List.sum_cons] at hs
    by_cases hA : a = m + 1
    · subst hA
      obtain ⟨c, hc⟩ := h2 l (by omega) (fun x hx => hm x (by simp [hx])) hp.2
      exact ⟨c, by simpa using hc⟩
    · refine h1 (a :: l) (by rw [List.sum_cons]; omega) (fun x hx => ?_) (List.pairwise_cons.2 hp)
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨ha, by omega⟩
      · exact ⟨(hm x (by simp [hx])).1, (hp.1 x hx).trans (by omega)⟩

'''
cnt=0
def gen(pre,n,m):
    global o,cnt
    m=min(m,n); L=list(parts(n,m)); name='good'+''.join('_%d'%x for x in pre)+'_le_%d'%m
    if len(L)<=LIM:
        N=sum(cut[tuple(pre+p)]<<(32*t) for t,p in enumerate(L)); cnt+=1
        o+='set_option maxRecDepth 100000 in\nlemma %s : Good %s %d %d :=\n  good_of_check (k := %d) (code :=\n    0x%x)\n    (by decide +kernel)\n\n'%(name,pre,n,m,len(L),N)
    else:
        a=gen(pre,n,m-1); b,bm=gen(pre+[m],n-m,m),min(m,n-m)
        bb=b if bm==m else '(%s.mono (by norm_num))'%b
        o+='lemma %s : Good %s %d %d :=\n  good_split (n := %d) (m := %d) %s %s\n\n'%(name,pre,n,m,n-m,m-1,a,bb)
    return name
o+='''/-- Parts of a list with sum `n` are at most `n`, so the bound may be enlarged. -/
lemma Good.mono {pre : List ℕ} {n m : ℕ} (h : Good pre n n) (_ : n ≤ m) : Good pre n m := by
  intro l hs hm hp
  exact h l hs (fun x hx => ⟨(hm x hx).1, hs ▸ List.le_sum_of_mem hx⟩) hp

'''
top=gen([],32,32)
t=s[j:]
a=t.index('  have hmem :'); b=t.index('  refine ⟨cutPartition c')
t=t[:a]+'''  obtain ⟨c, hc⟩ := %s (l.parts.sort (· ≥ ·)) hsum (fun x hx => by
    rw [Multiset.mem_sort] at hx
    exact ⟨l.parts_pos hx, hl ▸ Multiset.le_sum_of_mem hx⟩) (Multiset.pairwise_sort _ _)
'''%top+t[b:].replace('hc, Multiset.sort_eq','hc, List.nil_append, Multiset.sort_eq')
open(sys.argv[3],'w').write(s[:i]+o+t); print(cnt,'chunks')
