"""Replace the list literal by numerals in base 2^32 (one per chunk), and split the kernel check into chunks."""
import re,sys
s=open('solution.lean').read(); K=int(sys.argv[1])
i=s.index('set_option maxRecDepth 100000 in\n/-- One set'); j=s.index('lemma T_CPET')
c=[int(x) for x in re.findall(r'\d+',s[s.index('def certs',i):s.index(']',s.index('def certs',i))])]
assert len(c)==8349
ch=[c[k:k+K] for k in range(0,len(c),K)]
o='''/-- The first `k` digits of `N` in base `2 ^ 32`. -/
def digits32 : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, N => N %% 4294967296 :: digits32 k (N / 4294967296)

/-! One set of cut edges for each of the `8349` partitions of `32`, in the order of `allParts`, in
chunks of %d; the sets of a chunk are the digits of one numeral in base `2 ^ 32`. -/

'''%K
for n,x in enumerate(ch):
    N=sum(v<<(32*t) for t,v in enumerate(x))
    o+='/-- Chunk %d of the sets of cut edges. -/\ndef code%d : ℕ :=\n  0x%x\n\n'%(n,n,N)
    o+='set_option maxRecDepth 100000 in\nlemma chunk%d : (((allParts 32 32 32).drop %d).take %d == (digits32 %d code%d).map typeOf) = true := by\n  decide +kernel\n\n'%(n,n*K,K,len(x),n)
o+='''lemma mem_drop_split {α : Type} {a : α} (L : List α) (i k : ℕ) (h : a ∈ L.drop i) :
    a ∈ (L.drop i).take k ∨ a ∈ L.drop (i + k) := by
  rw [← List.take_append_drop k (L.drop i), List.mem_append, List.drop_drop] at h
  exact h

lemma chunk_mem {l : List ℕ} {A : List (List ℕ)} {B : List ℕ} (h : (A == B.map typeOf) = true)
    (hl : l ∈ A) : ∃ c, typeOf c = l := by
  rw [eq_of_beq h, List.mem_map] at hl
  obtain ⟨c, -, hc⟩ := hl
  exact ⟨c, hc⟩

set_option maxRecDepth 100000 in
lemma length_allParts : (allParts 32 32 32).length = 8349 := by decide +kernel

lemma exists_cut {l : List ℕ} (h : l ∈ allParts 32 32 32) : ∃ c, typeOf c = l := by
  have h : l ∈ (allParts 32 32 32).drop 0 := h
'''
for n in range(len(ch)):
    o+='  rcases mem_drop_split _ _ %d h with h | h\n  · exact chunk_mem chunk%d h\n'%(K,n)
o+='''  rw [List.drop_of_length_le (by rw [length_allParts]; norm_num)] at h
  exact absurd h List.not_mem_nil

'''
t=s[j:].replace('  rw [eq_of_beq certs_ok, List.mem_map] at hmem\n  obtain ⟨c, -, hc⟩ := hmem\n','  obtain ⟨c, hc⟩ := exists_cut hmem\n')
open(sys.argv[2],'w').write(s[:i]+o+t)
