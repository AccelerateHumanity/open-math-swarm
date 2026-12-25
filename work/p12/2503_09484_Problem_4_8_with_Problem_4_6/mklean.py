"""Build solution.lean from the scaffolding of the accepted file for Problem 4.7 (same folder level) and certs.txt."""
import sys
src=open('../2503_09484_Problem_4_7/solution.lean').read(); certs=open(sys.argv[1]).read().strip()
a=src.index('/-- A spider is a tree'); b=src.index('lemma par_lt'); 
head=src[:a]+'''/-- Problem 4.8 of E. Y. H. Li, "A quantitative way to e-positivity of trees" (arXiv:2503.09484),
as an assertion: every tree that has maximum degree `4` and a connected partition of every type
(CPET) has an odd number of vertices. -/
def Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree → IsCPET T → T.maxDegree = 4 → Odd (Fintype.card V)

/-- The first question of Problem 4.6 of the same paper, as an assertion: every CPET tree with
maximum degree `4` has a vertex of degree `4` that is adjacent to at least two leaves. -/
def TwoLeavesStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree → IsCPET T → T.maxDegree = 4 →
      ∃ v, T.degree v = 4 ∧ 2 ≤ (univ.filter fun u => T.Adj v u ∧ T.degree u = 1).card

/-! ### The tree

The spider with legs of length `16, 12, 2, 1`. The vertex `12` is the centre, `0, ..., 11` is the
leg of length `12`, `13` is a leaf, `14, 15` and `16, ..., 31` are the other two legs. -/

/-- The parent of a vertex, the tree being rooted at `0`. -/
def par (v : ℕ) : ℕ := if v = 14 ∨ v = 16 then 12 else v - 1

'''
t=src[b:]; i=t.index('lemma T_not_spider'); j=t.index('/-! ### Connected partitions'); t=t[:i]+t[j:]
i=t.index('def certs'); j=t.index('set_option',i)
pre=t[:i]; post=t[j:]
fix=lambda s: s.replace('T.degree v = 48','T.degree v = 62').replace('card_fin 25','card_fin 32').replace('Fin 25','Fin 32').replace('n < 25','n < 32').replace('top c 25','top c 32').replace('range 25','range 32').replace('finRange 25','finRange 32').replace('top_fuel c 24','top_fuel c 31').replace('on `25`','on `32`').replace('25 25 25','32 32 32').replace('= 25','= 32').replace('25 25','32 32').replace('`1958` partitions of `25`','`8349` partitions of `32`')
pre=fix(pre); post=fix(post)
i=post.index('/-- The answer to')
post=post[:i]+'''/-- The first question of Problem 4.6 also has a negative answer: the only vertex of degree `4` of `T`
is `12`, and `13` is its only neighbour that is a leaf. -/
theorem not_twoLeavesStatement : ¬ TwoLeavesStatement := by
  intro h
  obtain ⟨v, hv, h2⟩ := h (Fin 32) T T_isTree T_CPET T_maxDegree
  have key : ∀ v : Fin 32, T.degree v = 4 →
      (univ.filter fun u => T.Adj v u ∧ T.degree u = 1).card = 1 := by decide +kernel
  have h1 := key v hv
  have h3 : (univ.filter fun u => T.Adj v u ∧ T.degree u = 1).card = 1 := by convert h1
  omega

/-- The answer to Problem 4.8 is negative: `T` is a CPET tree with maximum degree `4` and `32`
vertices. -/
theorem solution : ¬ Statement := by
  intro h
  have := h (Fin 32) T T_isTree T_CPET T_maxDegree
  rw [Fintype.card_fin] at this
  exact absurd this (by decide)

end Swarm
'''
c='\n'.join('  '+l.replace(',',', ').strip() for l in certs.split('\n'))
open(sys.argv[2],'w').write(head+pre+'def certs : List ℕ := [\n'+c+']\n\n'+post)
