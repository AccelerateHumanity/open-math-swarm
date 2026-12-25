import Mathlib

namespace Swarm

open Set Filter

/-- An axis-parallel rectangle with natural number side lengths: `(x, y)` is its lower left corner,
`w` its width and `h` its height.  (Only the sides are required to be integers.) -/
structure Rect where
  /-- abscissa of the lower left corner -/
  x : ℝ
  /-- ordinate of the lower left corner -/
  y : ℝ
  /-- width -/
  w : ℕ
  /-- height -/
  h : ℕ

/-- The closed region of the plane covered by a rectangle. -/
def Rect.region (r : Rect) : Set (ℝ × ℝ) := Icc r.x (r.x + r.w) ×ˢ Icc r.y (r.y + r.h)

/-- The area of a rectangle. -/
def Rect.area (r : Rect) : ℕ := r.w * r.h

/-- Two rectangles are congruent when they have the same side lengths, possibly after a rotation by
a right angle. -/
def Rect.Congruent (r s : Rect) : Prop := (r.w = s.w ∧ r.h = s.h) ∨ (r.w = s.h ∧ r.h = s.w)

/-- `R` is a Mondrian partition of the `n × n` square `[0, n] × [0, n]` into `k` rectangles: the
rectangles have positive integer sides, they cover exactly the square, their interiors are pairwise
disjoint, and they are pairwise noncongruent. -/
structure IsMondrian {k : ℕ} (n : ℕ) (R : Fin k → Rect) : Prop where
  pos : ∀ i, 0 < (R i).w ∧ 0 < (R i).h
  cover : ⋃ i, (R i).region = Icc (0 : ℝ) n ×ˢ Icc (0 : ℝ) n
  disjoint : ∀ i j, i ≠ j → Disjoint (interior (R i).region) (interior (R j).region)
  noncongruent : ∀ i j, i ≠ j → ¬ (R i).Congruent (R j)

/-- The defect of a family of rectangles: the largest area minus the smallest area. -/
noncomputable def defect {k : ℕ} (R : Fin k → Rect) : ℕ := (⨆ i, (R i).area) - ⨅ i, (R i).area

/-- The minimum defect over all Mondrian partitions of the `n × n` square into exactly `k`
rectangles (`⊤` if there is no such partition). -/
noncomputable def minDefect (k n : ℕ) : ℕ∞ :=
  ⨅ (R : Fin k → Rect) (_ : IsMondrian n R), (defect R : ℕ∞)

/-- Conjecture 1 of C. O'Kuhn and F. Slaughter, *A Bounded-Defect Construction for the Mondrian Art
Problem*, arXiv:2610.19193: for partitions of the `n × n` square into seven pairwise noncongruent
integer-sided rectangles, the minimum defect `M(n)` satisfies `liminf_{n → ∞} M(n) = 280`. -/
def Statement : Prop := liminf (fun n : ℕ => minDefect 7 n) atTop = 280

/-! ### A finite symbolic search

Coordinates are represented by symbols (natural numbers): `0` stands for `0`, `1` stands for the
side `n` of the square, all others are unknown.  A symbolic rectangle is `(x0, y0, x1, y1)`. -/

/-- A symbolic rectangle `(x0, y0, x1, y1)`. -/
abbrev SR := ℕ × ℕ × ℕ × ℕ

/-- equality test of symbolic rectangles -/
def req (a b : SR) : Bool :=
  Nat.beq a.1 b.1 && (Nat.beq a.2.1 b.2.1 && (Nat.beq a.2.2.1 b.2.2.1 && Nat.beq a.2.2.2 b.2.2.2))

/-- membership test -/
def rmem (P : List SR) (a : SR) : Bool := P.any fun b => req a b

/-- two rectangles share a full side -/
def fullC (P : List SR) : Bool :=
  P.any fun a => P.any fun b =>
    (Nat.beq a.2.2.1 b.1 && (Nat.beq a.2.1 b.2.1 && Nat.beq a.2.2.2 b.2.2.2)) ||
    (Nat.beq a.2.2.2 b.2.1 && (Nat.beq a.1 b.1 && Nat.beq a.2.2.1 b.2.2.1))

/-- a rectangle covers everything -/
def wholeC (P : List SR) : Bool := rmem P (0, 0, 1, 1)

/-- image of a rectangle under a symmetry of the square -/
def mk (fx fy sw : Bool) (X0 Y0 X1 Y1 : ℕ) : SR :=
  bif sw then
    (bif fy then Y1 else Y0, bif fx then X1 else X0, bif fy then Y0 else Y1, bif fx then X0 else X1)
  else
    (bif fx then X1 else X0, bif fy then Y1 else Y0, bif fx then X0 else X1, bif fy then Y0 else Y1)

/-- the inverse of `mk` -/
def unmk (fx fy sw : Bool) (a : SR) : SR :=
  bif sw then
    (bif fx then a.2.2.2 else a.2.1, bif fy then a.2.2.1 else a.1,
      bif fx then a.2.1 else a.2.2.2, bif fy then a.1 else a.2.2.1)
  else
    (bif fx then a.2.2.1 else a.1, bif fy then a.2.2.2 else a.2.1,
      bif fx then a.1 else a.2.2.1, bif fy then a.2.1 else a.2.2.2)

/-- four rectangles form the arms of a pinwheel, up to the reflection `fx` -/
def pinC (P : List SR) (fx : Bool) : Bool :=
  P.any fun A =>
    let x0 := (unmk fx false false A).1
    let y0 := (unmk fx false false A).2.1
    let x2 := (unmk fx false false A).2.2.1
    let y1 := (unmk fx false false A).2.2.2
    rmem P (mk fx false false x0 y0 x2 y1) &&
    P.any fun C =>
      let x1 := (unmk fx false false C).1
      let y2 := (unmk fx false false C).2.1
      let x3 := (unmk fx false false C).2.2.1
      let y3 := (unmk fx false false C).2.2.2
      rmem P (mk fx false false x2 y0 x3 y2) && (rmem P (mk fx false false x0 y1 x1 y3) &&
        rmem P (mk fx false false x1 y2 x3 y3))

/-- the layout with a reflection symmetry, up to the symmetry `(fx, false, sw)` -/
def symC (P : List SR) (fx sw : Bool) : Bool :=
  let zx := bif fx then 1 else 0
  let ox := bif fx then 0 else 1
  P.any fun A =>
    let p := (unmk fx false sw A).2.2.1
    let y2 := (unmk fx false sw A).2.2.2
    rmem P (mk fx false sw zx 0 p y2) &&
    P.any fun B =>
      let y4 := (unmk fx false sw B).2.2.2
      rmem P (mk fx false sw p 0 ox y4) &&
      P.any fun C =>
        let m := (unmk fx false sw C).1
        let q := (unmk fx false sw C).2.2.1
        let y5 := (unmk fx false sw C).2.2.2
        rmem P (mk fx false sw m y4 q y5) && (rmem P (mk fx false sw zx y5 q 1) &&
          (rmem P (mk fx false sw q y4 ox 1) && rmem P (mk fx false sw m y2 p y4)))

/-- the seven rectangles form the Blanche Descartes layout, up to the symmetry `(fx, fy, sw)` -/
def blaC (P : List SR) (fx fy sw : Bool) : Bool :=
  let zx := bif fx then 1 else 0
  let ox := bif fx then 0 else 1
  let zy := bif fy then 1 else 0
  let oy := bif fy then 0 else 1
  P.any fun A =>
    let a := (unmk fx fy sw A).2.2.1
    let f := (unmk fx fy sw A).2.2.2
    rmem P (mk fx fy sw zx zy a f) &&
    P.any fun B =>
      let b := (unmk fx fy sw B).2.2.1
      let d := (unmk fx fy sw B).2.1
      rmem P (mk fx fy sw a d b f) &&
      P.any fun C =>
        let c := (unmk fx fy sw C).1
        let e := (unmk fx fy sw C).2.1
        rmem P (mk fx fy sw c e ox oy) &&
        (rmem P (mk fx fy sw a zy ox d) && (rmem P (mk fx fy sw zx f c oy) &&
          (rmem P (mk fx fy sw b d ox e) && rmem P (mk fx fy sw b e c f))))

/-- the layout is one of the recognised ones -/
def leafC (P : List SR) : Bool :=
  fullC P || (wholeC P || (pinC P false || (pinC P true ||
    ((symC P false false || (symC P true false || (symC P false true || symC P true true))) ||
    ((blaC P false false false || (blaC P true false false || (blaC P false true false ||
      blaC P true true false))) ||
    (blaC P false false true || (blaC P true false true || (blaC P false true true ||
      blaC P true true true))))))))

/-- `ltC t F a b`: the strict inequality `a < b` follows from the list `F` by at most `t` steps -/
def ltC : ℕ → List (ℕ × ℕ) → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | t + 1, F, a, b => F.any fun p => Nat.beq p.1 a && (Nat.beq p.2 b || ltC t F p.2 b)

/-- replace the symbol `a` by `b` -/
def sb (a b z : ℕ) : ℕ := bif Nat.beq z a then b else z

/-- substitution in rectangles -/
def sbR (a b : ℕ) (P : List SR) : List SR :=
  P.map fun r => (sb a b r.1, sb a b r.2.1, sb a b r.2.2.1, sb a b r.2.2.2)

/-- substitution in lists of pairs -/
def sbP (a b : ℕ) (P : List (ℕ × ℕ)) : List (ℕ × ℕ) := P.map fun r => (sb a b r.1, sb a b r.2)

/-- The search.  `run t m r k P L xl xr y R F`: `t` fuel, `m` phase, `r` rectangles left,
`k` next fresh symbol, `P` placed rectangles, skyline = `L` (to the left, nearest first, by left
end and height), the current segment `[xl, xr)` of height `y`, and `R` (to the right, by right end
and height), `F` known strict inequalities. -/
def run : ℕ → ℕ → ℕ → ℕ → List SR → List (ℕ × ℕ) → ℕ → ℕ → ℕ → List (ℕ × ℕ) →
    List (ℕ × ℕ) → Bool
  | 0, _, _, _, _, _, _, _, _, _, _ => false
  | t + 1, m, r, k, P, L, xl, xr, y, R, F =>
    match m with
    | 0 =>
      fullC P ||
      match L with
      | [] => run t 1 r k P [] xl xr y R F
      | (s, z) :: L' =>
        bif ltC 9 F y z then run t 1 r k P ((s, z) :: L') xl xr y R F
        else bif ltC 9 F z y then run t 0 r k P L' s xl z ((xr, y) :: R) F
        else run t 0 r k (sbR y z P) (sbP y z L') s xr z (sbP y z R) (sbP y z F) &&
          (run t 0 r k P L' s xl z ((xr, y) :: R) ((z, y) :: F) &&
            run t 1 r k P ((s, z) :: L') xl xr y R ((y, z) :: F))
    | 1 =>
      match R with
      | [] => run t 2 r k P L xl xr y [] F
      | (s, z) :: R' =>
        bif ltC 9 F y z then run t 2 r k P L xl xr y ((s, z) :: R') F
        else bif ltC 9 F z y then run t 0 r k P ((xl, y) :: L) xr s z R' F
        else run t 0 r k (sbR y z P) (sbP y z L) xl s z (sbP y z R') (sbP y z F) &&
          (run t 0 r k P ((xl, y) :: L) xr s z R' ((z, y) :: F) &&
            run t 2 r k P L xl xr y ((s, z) :: R') ((y, z) :: F))
    | 2 =>
      match L with
      | [] =>
        match R with
        | [] => leafC (sbR y 1 P) && run t 3 r k P [] xl xr y [] F
        | q :: R' => run t 3 r k P [] xl xr y (q :: R') F
      | q :: L' => run t 3 r k P (q :: L') xl xr y R F
    | _ =>
      match r with
      | 0 => true
      | r + 1 =>
        run t 0 r (k + 1) ((xl, y, xr, k) :: P) L xl xr k R ((y, k) :: F) &&
          run t 3 r (k + 2) ((xl, y, k + 1, k) :: P) ((xl, k) :: L) (k + 1) xr y R ((y, k) :: F)

theorem run_ok : run 60 3 7 2 [] [] 0 1 0 [] [] = true := by decide +kernel
/-! ### Soundness of the search -/

/-- the half-open rectangle contains the point `(a, b)` -/
def inn (r : Rect) (a b : ℝ) : Prop := r.x ≤ a ∧ a < r.x + r.w ∧ r.y ≤ b ∧ b < r.y + r.h

/-- a tiling of `[0,n)²` by seven half-open rectangles -/
structure Til (n : ℝ) (R : Fin 7 → Rect) : Prop where
  npos : 0 < n
  pos : ∀ i, 0 < (R i).w ∧ 0 < (R i).h
  sub : ∀ i, 0 ≤ (R i).x ∧ (R i).x + (R i).w ≤ n ∧ 0 ≤ (R i).y ∧ (R i).y + (R i).h ≤ n
  cover : ∀ a b, 0 ≤ a → a < n → 0 ≤ b → b < n → ∃ i, inn (R i) a b
  disj : ∀ i j a b, inn (R i) a b → inn (R j) a b → i = j

/-- the symbolic rectangles of `P` are tiles, for the interpretation `ρ` of the symbols -/
def PR (R : Fin 7 → Rect) (ρ : ℕ → ℝ → Prop) (P : List SR) : Prop :=
  ∀ q ∈ P, ∃ i, ρ q.1 (R i).x ∧ ρ q.2.1 (R i).y ∧ ρ q.2.2.1 ((R i).x + (R i).w) ∧
    ρ q.2.2.2 ((R i).y + (R i).h)

/-- the inequalities of `F` are true -/
def FR (ρ : ℕ → ℝ → Prop) (F : List (ℕ × ℕ)) : Prop :=
  ∀ q ∈ F, ∃ a b, ρ q.1 a ∧ ρ q.2 b ∧ a < b

/-- skyline to the left of `a` -/
def LS (ρ : ℕ → ℝ → Prop) (H : ℝ → ℝ) : ℝ → List (ℕ × ℕ) → Prop
  | a, [] => a = 0
  | a, q :: L => ∃ s z, ρ q.1 s ∧ ρ q.2 z ∧ s < a ∧ (∀ t, s ≤ t → t < a → H t = z) ∧ LS ρ H s L

/-- skyline to the right of `b` -/
def RS (n : ℝ) (ρ : ℕ → ℝ → Prop) (H : ℝ → ℝ) : ℝ → List (ℕ × ℕ) → Prop
  | b, [] => b = n
  | b, q :: L => ∃ e z, ρ q.1 e ∧ ρ q.2 z ∧ b < e ∧ (∀ t, b ≤ t → t < e → H t = z) ∧ RS n ρ H e L

/-- the first segment of `L` is higher than `c` -/
def Hi (ρ : ℕ → ℝ → Prop) (c : ℝ) : List (ℕ × ℕ) → Prop
  | [] => True
  | q :: _ => ∃ z, ρ q.2 z ∧ c < z

/-- `ρ` is a partial function -/
def Fn (ρ : ℕ → ℝ → Prop) : Prop := ∀ s a b, ρ s a → ρ s b → a = b

/-- the invariant of the search -/
structure Inv (n : ℝ) (R : Fin 7 → Rect) (ρ : ℕ → ℝ → Prop) (H : ℝ → ℝ) (S : Finset (Fin 7))
    (r k : ℕ) (P : List SR) (L : List (ℕ × ℕ)) (xl xr y : ℕ) (Rs F : List (ℕ × ℕ))
    (a b c : ℝ) : Prop where
  fn : Fn ρ
  fresh : ∀ s v, ρ s v → s < k
  zero : ρ 0 0
  one : ρ 1 n
  hP : PR R ρ P
  hF : FR ρ F
  cov : ∀ u v, 0 ≤ u → u < n → 0 ≤ v → v < n → ((∃ i ∈ S, inn (R i) u v) ↔ v < H u)
  Hn : ∀ u, H u ≤ n
  H0 : ∀ u, 0 ≤ H u
  card : S.card + r = 7
  ha : ρ xl a
  hb : ρ xr b
  hc : ρ y c
  ab : a < b
  cur : ∀ t, a ≤ t → t < b → H t = c
  ls : LS ρ H a L
  rs : RS n ρ H b Rs

theorem LS.mono {ρ ρ' : ℕ → ℝ → Prop} {H H' : ℝ → ℝ} (h : ∀ s v, ρ s v → ρ' s v) :
    ∀ (L : List (ℕ × ℕ)) (a : ℝ), (∀ t, t < a → H' t = H t) → LS ρ H a L → LS ρ' H' a L
  | [], _, _, h2 => h2
  | _ :: L, _, h1, ⟨s, z, h3, h4, h5, h6, h7⟩ =>
    ⟨s, z, h _ _ h3, h _ _ h4, h5, fun t ht ht' => by rw [h1 t ht', h6 t ht ht'],
      LS.mono h L s (fun t ht => h1 t (ht.trans h5)) h7⟩

theorem RS.mono {n : ℝ} {ρ ρ' : ℕ → ℝ → Prop} {H H' : ℝ → ℝ} (h : ∀ s v, ρ s v → ρ' s v) :
    ∀ (L : List (ℕ × ℕ)) (b : ℝ), (∀ t, b ≤ t → H' t = H t) → RS n ρ H b L → RS n ρ' H' b L
  | [], _, _, h2 => h2
  | _ :: L, _, h1, ⟨s, z, h3, h4, h5, h6, h7⟩ =>
    ⟨s, z, h _ _ h3, h _ _ h4, h5, fun t ht ht' => by rw [h1 t ht, h6 t ht ht'],
      RS.mono h L s (fun t ht => h1 t (h5.le.trans ht)) h7⟩

theorem LS.nonneg {ρ : ℕ → ℝ → Prop} {H : ℝ → ℝ} :
    ∀ (L : List (ℕ × ℕ)) (a : ℝ), LS ρ H a L → 0 ≤ a
  | [], _, h => le_of_eq (Eq.symm h)
  | _ :: L, _, ⟨_, _, _, _, h5, _, h7⟩ => (LS.nonneg L _ h7).trans h5.le

theorem RS.le {n : ℝ} {ρ : ℕ → ℝ → Prop} {H : ℝ → ℝ} :
    ∀ (L : List (ℕ × ℕ)) (b : ℝ), RS n ρ H b L → b ≤ n
  | [], _, h => le_of_eq h
  | _ :: L, _, ⟨_, _, _, _, h5, _, h7⟩ => h5.le.trans (RS.le L _ h7)

theorem sb_rel {ρ : ℕ → ℝ → Prop} (hf : Fn ρ) {y z : ℕ} {c : ℝ} (hy : ρ y c) (hz : ρ z c)
    (s : ℕ) (v : ℝ) (h : ρ s v) : ρ (sb y z s) v := by
  unfold sb
  cases h1 : Nat.beq s y with
  | false => exact h
  | true =>
    have : s = y := Nat.eq_of_beq_eq_true h1
    subst this
    rw [hf _ _ _ h hy]; exact hz

theorem LS.sb {ρ : ℕ → ℝ → Prop} {H : ℝ → ℝ} {y z : ℕ}
    (h : ∀ s v, ρ s v → ρ (sb y z s) v) :
    ∀ (L : List (ℕ × ℕ)) (a : ℝ), LS ρ H a L → LS ρ H a (sbP y z L)
  | [], _, h2 => h2
  | _ :: L, _, ⟨s, z', h3, h4, h5, h6, h7⟩ =>
    ⟨s, z', h _ _ h3, h _ _ h4, h5, h6, LS.sb h L s h7⟩

theorem RS.sb {n : ℝ} {ρ : ℕ → ℝ → Prop} {H : ℝ → ℝ} {y z : ℕ}
    (h : ∀ s v, ρ s v → ρ (sb y z s) v) :
    ∀ (L : List (ℕ × ℕ)) (a : ℝ), RS n ρ H a L → RS n ρ H a (sbP y z L)
  | [], _, h2 => h2
  | _ :: L, _, ⟨s, z', h3, h4, h5, h6, h7⟩ =>
    ⟨s, z', h _ _ h3, h _ _ h4, h5, h6, RS.sb h L s h7⟩

theorem PR.sb {R : Fin 7 → Rect} {ρ : ℕ → ℝ → Prop} {y z : ℕ}
    (h : ∀ s v, ρ s v → ρ (sb y z s) v) {P : List SR} (hP : PR R ρ P) : PR R ρ (sbR y z P) := by
  intro q hq
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  obtain ⟨i, h1, h2, h3, h4⟩ := hP q' hq'
  exact ⟨i, h _ _ h1, h _ _ h2, h _ _ h3, h _ _ h4⟩

theorem FR.sb {ρ : ℕ → ℝ → Prop} {y z : ℕ}
    (h : ∀ s v, ρ s v → ρ (sb y z s) v) {F : List (ℕ × ℕ)} (hF : FR ρ F) : FR ρ (sbP y z F) := by
  intro q hq
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  obtain ⟨a, b, h1, h2, h3⟩ := hF q' hq'
  exact ⟨a, b, h _ _ h1, h _ _ h2, h3⟩

theorem FR.cons {ρ : ℕ → ℝ → Prop} {F : List (ℕ × ℕ)} (hF : FR ρ F) {y z : ℕ} {c d : ℝ}
    (hy : ρ y c) (hz : ρ z d) (h : c < d) : FR ρ ((y, z) :: F) := by
  intro q hq
  rcases List.mem_cons.1 hq with rfl | hq
  · exact ⟨c, d, hy, hz, h⟩
  · exact hF q hq

theorem ltC_sound {ρ : ℕ → ℝ → Prop} (hf : Fn ρ) {F : List (ℕ × ℕ)} (hF : FR ρ F) :
    ∀ (t a b : ℕ) (u v : ℝ), ltC t F a b = true → ρ a u → ρ b v → u < v := by
  intro t
  induction t with
  | zero => intro a b u v h; simp [ltC] at h
  | succ t ih =>
    intro a b u v h ha hb
    simp only [ltC, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨p, hp, h1, h2⟩ := h
    obtain ⟨u', v', h3, h4, h5⟩ := hF p hp
    rw [Nat.eq_of_beq_eq_true h1] at h3
    have e1 := hf _ _ _ h3 ha
    subst e1
    rcases h2 with h2 | h2
    · rw [Nat.eq_of_beq_eq_true h2] at h4
      rw [← hf _ _ _ h4 hb]; exact h5
    · exact h5.trans (ih _ _ _ _ h2 h4 hb)

/-- extend `ρ` by a new symbol -/
def ext (ρ : ℕ → ℝ → Prop) (k : ℕ) (v : ℝ) : ℕ → ℝ → Prop := fun s w => ρ s w ∨ (s = k ∧ w = v)

theorem ext_fn {ρ : ℕ → ℝ → Prop} {k : ℕ} {v : ℝ} (hf : Fn ρ) (h : ∀ s v, ρ s v → s < k) :
    Fn (ext ρ k v) := by
  rintro s a b (h1 | ⟨h1, h1'⟩) (h2 | ⟨h2, h2'⟩)
  · exact hf _ _ _ h1 h2
  · exact absurd (h _ _ h1) (by omega)
  · exact absurd (h _ _ h2) (by omega)
  · rw [h1', h2']

theorem ext_fresh {ρ : ℕ → ℝ → Prop} {k : ℕ} {v : ℝ} (h : ∀ s v, ρ s v → s < k) :
    ∀ s w, ext ρ k v s w → s < k + 1 := by
  rintro s a (h1 | ⟨h1, h1'⟩)
  · exact (h _ _ h1).trans (Nat.lt_succ_self k)
  · omega

theorem PR.mono {R : Fin 7 → Rect} {ρ ρ' : ℕ → ℝ → Prop} (h : ∀ s v, ρ s v → ρ' s v)
    {P : List SR} (hP : PR R ρ P) : PR R ρ' P := by
  intro q hq
  obtain ⟨i, h1, h2, h3, h4⟩ := hP q hq
  exact ⟨i, h _ _ h1, h _ _ h2, h _ _ h3, h _ _ h4⟩

theorem FR.mono {ρ ρ' : ℕ → ℝ → Prop} (h : ∀ s v, ρ s v → ρ' s v)
    {F : List (ℕ × ℕ)} (hF : FR ρ F) : FR ρ' F := by
  intro q hq
  obtain ⟨a, b, h1, h2, h3⟩ := hF q hq
  exact ⟨a, b, h _ _ h1, h _ _ h2, h3⟩

/-- the tile whose lower left corner is the left end of a valley -/
theorem valley {n : ℝ} {R : Fin 7 → Rect} (hT : Til n R) {ρ : ℕ → ℝ → Prop} {H : ℝ → ℝ}
    {S : Finset (Fin 7)} {r k : ℕ} {P : List SR} {L : List (ℕ × ℕ)} {xl xr y : ℕ}
    {Rs F : List (ℕ × ℕ)} {a b c : ℝ} (hI : Inv n R ρ H S r k P L xl xr y Rs F a b c)
    (hL : Hi ρ c L) (hR : Hi ρ c Rs) (hc : c < n) :
    ∃ i, i ∉ S ∧ (R i).x = a ∧ (R i).y = c ∧ (R i).x + (R i).w ≤ b := by
  have ha0 : 0 ≤ a := LS.nonneg _ _ hI.ls
  have hbn : b ≤ n := RS.le _ _ hI.rs
  have hab := hI.ab
  have hHa : H a = c := hI.cur a le_rfl hab
  have hc0 : 0 ≤ c := hHa ▸ hI.H0 a
  obtain ⟨i, hi⟩ := hT.cover a c ha0 (by linarith) hc0 hc
  have hiS : i ∉ S := by
    intro hS
    have := (hI.cov a c ha0 (by linarith) hc0 hc).1 ⟨i, hS, hi⟩
    linarith
  have key : ∀ u v, inn (R i) u v → ¬ v < H u := by
    intro u v huv hlt
    obtain ⟨s1, s2, s3, s4⟩ := hT.sub i
    obtain ⟨t1, t2, t3, t4⟩ := huv
    obtain ⟨j, hj, hj'⟩ := (hI.cov u v (by linarith) (by linarith) (by linarith) (by linarith)).2 hlt
    exact hiS (hT.disj i j u v ⟨t1, t2, t3, t4⟩ hj' ▸ hj)
  obtain ⟨t1, t2, t3, t4⟩ := hi
  obtain ⟨s1, s2, s3, s4⟩ := hT.sub i
  refine ⟨i, hiS, ?_, ?_, ?_⟩
  · refine le_antisymm t1 (le_of_not_gt fun hlt => ?_)
    have hls := hI.ls
    cases L with
    | nil => have : a = 0 := hls
             linarith
    | cons q L =>
      obtain ⟨s, z, _, h4, h5, h6, _⟩ := hls
      obtain ⟨z', h7, h8⟩ := hL
      have := hI.fn _ _ _ h4 h7
      subst this
      have hm : max (R i).x s < a := max_lt hlt h5
      apply key (max (R i).x s) c ⟨le_max_left _ _, by linarith, t3, t4⟩
      rw [h6 _ (le_max_right _ _) hm]; exact h8
  · refine le_antisymm t3 (le_of_not_gt fun hlt => ?_)
    apply key a (R i).y ⟨t1, t2, le_rfl, by linarith⟩
    rw [hHa]; exact hlt
  · refine le_of_not_gt fun hlt => ?_
    have hrs := hI.rs
    cases Rs with
    | nil => have : b = n := hrs
             linarith
    | cons q L =>
      obtain ⟨s, z, _, h4, h5, h6, _⟩ := hrs
      obtain ⟨z', h7, h8⟩ := hR
      have := hI.fn _ _ _ h4 h7
      subst this
      apply key b c ⟨by linarith, hlt, t3, t4⟩
      rw [h6 _ le_rfl h5]; exact h8

open Classical in
theorem sound {n : ℝ} {R : Fin 7 → Rect} (hT : Til n R)
    (hleaf : ∀ ρ P, Fn ρ → ρ 0 0 → ρ 1 n → PR R ρ P → leafC P = true → False) :
    ∀ (t m r k : ℕ) (P : List SR) (L : List (ℕ × ℕ)) (xl xr y : ℕ) (Rs F : List (ℕ × ℕ)),
      run t m r k P L xl xr y Rs F = true →
      ∀ ρ H S a b c, Inv n R ρ H S r k P L xl xr y Rs F a b c →
        (1 ≤ m → Hi ρ c L) → (2 ≤ m → Hi ρ c Rs) → (3 ≤ m → c < n) → False := by
  intro t
  induction t with
  | zero => intro m r k P L xl xr y Rs F h; simp [run] at h
  | succ t ih =>
    intro m r k P L xl xr y Rs F h ρ H S a b c hI h1 h2 h3
    match m, h1, h2, h3 with
    | 0, _, _, _ =>
      simp only [run, Bool.or_eq_true] at h
      rcases h with h | h
      · exact hleaf ρ P hI.fn hI.zero hI.one hI.hP (by simp [leafC, h])
      cases L with
      | nil => exact ih _ _ _ _ _ _ _ _ _ _ h ρ H S a b c hI (fun _ => trivial) (by omega) (by omega)
      | cons q L =>
        obtain ⟨s, z⟩ := q
        obtain ⟨s', z', g1, g2, g3, g4, g5⟩ := hI.ls
        simp only at g1 g2 h
        have gt_case : ∀ F', FR ρ F' → z' < c →
            Inv n R ρ H S r k P L s xl z ((xr, y) :: Rs) F' s' a z' := fun F' hF' _ =>
          { hI with
            hF := hF', ha := g1, hb := hI.ha, hc := g2, ab := g3, cur := g4, ls := g5
            rs := ⟨b, c, hI.hb, hI.hc, hI.ab, hI.cur, hI.rs⟩ }
        cases e1 : ltC 9 F y z with
        | true =>
          rw [e1] at h
          exact ih _ _ _ _ _ _ _ _ _ _ h ρ H S a b c hI
            (fun _ => ⟨z', g2, ltC_sound hI.fn hI.hF _ _ _ _ _ e1 hI.hc g2⟩) (by omega) (by omega)
        | false =>
          rw [e1] at h
          cases e2 : ltC 9 F z y with
          | true =>
            rw [e2] at h
            exact ih _ _ _ _ _ _ _ _ _ _ h ρ H S s' a z'
              (gt_case F hI.hF (ltC_sound hI.fn hI.hF _ _ _ _ _ e2 g2 hI.hc))
              (by omega) (by omega) (by omega)
          | false =>
            rw [e2] at h
            simp only [Bool.cond_false, Bool.and_eq_true] at h
            obtain ⟨h4, h5, h6⟩ := h
            rcases lt_trichotomy c z' with hlt | heq | hgt
            · exact ih _ _ _ _ _ _ _ _ _ _ h6 ρ H S a b c
                { hI with hF := hI.hF.cons hI.hc g2 hlt } (fun _ => ⟨z', g2, hlt⟩)
                (by omega) (by omega)
            · subst heq
              have hs := sb_rel hI.fn hI.hc g2
              exact ih _ _ _ _ _ _ _ _ _ _ h4 ρ H S s' b c
                { hI with
                  hP := hI.hP.sb hs, hF := hI.hF.sb hs, ha := g1, hc := g2, ab := g3.trans hI.ab
                  cur := fun t ht ht' => by
                    rcases lt_or_ge t a with hh | hh
                    · exact g4 t ht hh
                    · exact hI.cur t hh ht'
                  ls := LS.sb hs _ _ g5, rs := RS.sb hs _ _ hI.rs }
                (by omega) (by omega) (by omega)
            · exact ih _ _ _ _ _ _ _ _ _ _ h5 ρ H S s' a z'
                (gt_case _ (hI.hF.cons g2 hI.hc hgt) hgt) (by omega) (by omega) (by omega)
    | 1, h1, _, _ =>
      have h1 := h1 le_rfl
      simp only [run] at h
      cases Rs with
      | nil => exact ih _ _ _ _ _ _ _ _ _ _ h ρ H S a b c hI (fun _ => h1) (fun _ => trivial) (by omega)
      | cons q Rs =>
        obtain ⟨s, z⟩ := q
        obtain ⟨s', z', g1, g2, g3, g4, g5⟩ := hI.rs
        simp only at g1 g2 h
        have gt_case : ∀ F', FR ρ F' → z' < c →
            Inv n R ρ H S r k P ((xl, y) :: L) xr s z Rs F' b s' z' := fun F' hF' _ =>
          { hI with
            hF := hF', ha := hI.hb, hb := g1, hc := g2, ab := g3, cur := g4, rs := g5
            ls := ⟨a, c, hI.ha, hI.hc, hI.ab, hI.cur, hI.ls⟩ }
        cases e1 : ltC 9 F y z with
        | true =>
          rw [e1] at h
          exact ih _ _ _ _ _ _ _ _ _ _ h ρ H S a b c hI (fun _ => h1)
            (fun _ => ⟨z', g2, ltC_sound hI.fn hI.hF _ _ _ _ _ e1 hI.hc g2⟩) (by omega)
        | false =>
          rw [e1] at h
          cases e2 : ltC 9 F z y with
          | true =>
            rw [e2] at h
            exact ih _ _ _ _ _ _ _ _ _ _ h ρ H S b s' z'
              (gt_case F hI.hF (ltC_sound hI.fn hI.hF _ _ _ _ _ e2 g2 hI.hc))
              (by omega) (by omega) (by omega)
          | false =>
            rw [e2] at h
            simp only [Bool.cond_false, Bool.and_eq_true] at h
            obtain ⟨h4, h5, h6⟩ := h
            rcases lt_trichotomy c z' with hlt | heq | hgt
            · exact ih _ _ _ _ _ _ _ _ _ _ h6 ρ H S a b c
                { hI with hF := hI.hF.cons hI.hc g2 hlt } (fun _ => h1) (fun _ => ⟨z', g2, hlt⟩)
                (by omega)
            · subst heq
              have hs := sb_rel hI.fn hI.hc g2
              exact ih _ _ _ _ _ _ _ _ _ _ h4 ρ H S a s' c
                { hI with
                  hP := hI.hP.sb hs, hF := hI.hF.sb hs, hb := g1, hc := g2, ab := hI.ab.trans g3
                  cur := fun t ht ht' => by
                    rcases lt_or_ge t b with hh | hh
                    · exact hI.cur t ht hh
                    · exact g4 t hh ht'
                  ls := LS.sb hs _ _ hI.ls, rs := RS.sb hs _ _ g5 }
                (by omega) (by omega) (by omega)
            · exact ih _ _ _ _ _ _ _ _ _ _ h5 ρ H S b s' z'
                (gt_case _ (hI.hF.cons g2 hI.hc hgt) hgt) (by omega) (by omega) (by omega)
    | 2, h1, h2, _ =>
      have h1 := h1 (by omega)
      have h2 := h2 le_rfl
      simp only [run] at h
      cases L with
      | cons q L =>
        obtain ⟨z, g1, g2⟩ := h1
        obtain ⟨s', z', g1', g2', g3, g4, g5⟩ := hI.ls
        have e := hI.fn _ _ _ g1 g2'
        have := hI.Hn s'
        rw [g4 s' le_rfl g3, ← e] at this
        exact ih _ _ _ _ _ _ _ _ _ _ h ρ H S a b c hI (fun _ => ⟨z, g1, g2⟩) (fun _ => h2)
          (fun _ => by linarith)
      | nil =>
        cases Rs with
        | cons q Rs =>
          obtain ⟨z, g1, g2⟩ := h2
          obtain ⟨s', z', g1', g2', g3, g4, g5⟩ := hI.rs
          have e := hI.fn _ _ _ g1 g2'
          have := hI.Hn b
          rw [g4 b le_rfl g3, ← e] at this
          exact ih _ _ _ _ _ _ _ _ _ _ h ρ H S a b c hI (fun _ => trivial) (fun _ => ⟨z, g1, g2⟩)
            (fun _ => by linarith)
        | nil =>
          simp only [Bool.and_eq_true] at h
          have hcn : c ≤ n := by
            have := hI.Hn a
            rwa [hI.cur a le_rfl hI.ab] at this
          rcases hcn.lt_or_eq with hlt | heq
          · exact ih _ _ _ _ _ _ _ _ _ _ h.2 ρ H S a b c hI (fun _ => trivial) (fun _ => trivial)
              (fun _ => hlt)
          · exact hleaf ρ _ hI.fn hI.zero hI.one
              (hI.hP.sb (sb_rel hI.fn hI.hc (heq ▸ hI.one))) h.1
    | m + 3, h1, h2, h3 =>
      have h1 := h1 (by omega)
      have h2 := h2 (by omega)
      have h3 := h3 (by omega)
      obtain ⟨i, hiS, hx, hy, hw⟩ := valley hT hI h1 h2 h3
      simp only [run] at h
      cases r with
      | zero =>
        have hc := hI.card
        have : S = Finset.univ := (Finset.card_eq_iff_eq_univ S).1 (by simpa using hc)
        exact hiS (this ▸ Finset.mem_univ i)
      | succ r =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨p1, p2⟩ := hT.pos i
        have p1' : (0 : ℝ) < (R i).w := by exact_mod_cast p1
        have p2' : (0 : ℝ) < (R i).h := by exact_mod_cast p2
        obtain ⟨s1, s2, s3, s4⟩ := hT.sub i
        have hab := hI.ab
        set H' : ℝ → ℝ := fun t =>
          if (R i).x ≤ t ∧ t < (R i).x + (R i).w then (R i).y + (R i).h else H t with hH'
        have hin : ∀ t, a ≤ t → t < (R i).x + (R i).w → H' t = (R i).y + (R i).h := by
          intro t ht ht'
          simp only [hH']; rw [ite_eq_left ⟨by linarith, ht'⟩]
        have hl : ∀ t, t < a → H' t = H t := by
          intro t ht
          simp only [hH']; rw [ite_eq_right]; rintro ⟨h, _⟩; linarith
        have hr : ∀ t, (R i).x + (R i).w ≤ t → H' t = H t := by
          intro t ht
          simp only [hH']; rw [ite_eq_right]; rintro ⟨_, h⟩; linarith
        have hcov : ∀ u v, 0 ≤ u → u < n → 0 ≤ v → v < n →
            ((∃ j ∈ insert i S, inn (R j) u v) ↔ v < H' u) := by
          intro u v u0 u1 v0 v1
          have hh := hI.cov u v u0 u1 v0 v1
          constructor
          · rintro ⟨j, hj, hj'⟩
            rcases Finset.mem_insert.1 hj with rfl | hj
            · obtain ⟨t1, t2, t3, t4⟩ := hj'
              rw [hin u (by linarith) t2]; exact t4
            · have h7 := hh.1 ⟨j, hj, hj'⟩
              by_cases h8 : (R i).x ≤ u ∧ u < (R i).x + (R i).w
              · rw [hin u (by linarith [h8.1]) h8.2]
                rw [hI.cur u (by linarith [h8.1]) (by linarith [h8.2])] at h7
                linarith
              · simp only [hH']; rw [ite_eq_right h8]; exact h7
          · intro h7
            by_cases h8 : (R i).x ≤ u ∧ u < (R i).x + (R i).w
            · rw [hin u (by linarith [h8.1]) h8.2] at h7
              rcases lt_or_ge v c with h9 | h9
              · rw [hI.cur u (by linarith [h8.1]) (by linarith [h8.2])] at hh
                obtain ⟨j, hj, hj'⟩ := hh.2 h9
                exact ⟨j, Finset.mem_insert_of_mem hj, hj'⟩
              · exact ⟨i, Finset.mem_insert_self _ _, h8.1, h8.2, by linarith, h7⟩
            · simp only [hH'] at h7; rw [ite_eq_right h8] at h7
              obtain ⟨j, hj, hj'⟩ := hh.2 h7
              exact ⟨j, Finset.mem_insert_of_mem hj, hj'⟩
        have hHn : ∀ u, H' u ≤ n := by
          intro u; simp only [hH']; split_ifs
          · exact s4
          · exact hI.Hn u
        have hH0 : ∀ u, 0 ≤ H' u := by
          intro u; simp only [hH']; split_ifs
          · linarith
          · exact hI.H0 u
        have hcard : (insert i S).card + r = 7 := by
          rw [Finset.card_insert_of_notMem hiS]; have := hI.card; omega
        set ρ1 := ext ρ k ((R i).y + (R i).h) with hρ1
        have e1 : ∀ s v, ρ s v → ρ1 s v := fun s v h => Or.inl h
        have f1 : Fn ρ1 := ext_fn hI.fn hI.fresh
        have r1 : ∀ s v, ρ1 s v → s < k + 1 := ext_fresh hI.fresh
        have k1 : ρ1 k ((R i).y + (R i).h) := Or.inr ⟨rfl, rfl⟩
        rcases hw.lt_or_eq with hlt | heq
        · set ρ2 := ext ρ1 (k + 1) ((R i).x + (R i).w) with hρ2
          have e2 : ∀ s v, ρ1 s v → ρ2 s v := fun s v h => Or.inl h
          have e3 : ∀ s v, ρ s v → ρ2 s v := fun s v h => e2 _ _ (e1 _ _ h)
          have k2 : ρ2 (k + 1) ((R i).x + (R i).w) := Or.inr ⟨rfl, rfl⟩
          refine ih _ _ _ _ _ _ _ _ _ _ h.2 ρ2 H' (insert i S) ((R i).x + (R i).w) b c
            { fn := ext_fn f1 r1
              fresh := ext_fresh r1
              zero := e3 _ _ hI.zero
              one := e3 _ _ hI.one
              hP := ?_
              hF := (hI.hF.mono e3).cons (e3 _ _ hI.hc) (e2 _ _ k1) (by linarith)
              cov := hcov, Hn := hHn, H0 := hH0, card := hcard
              ha := k2, hb := e3 _ _ hI.hb, hc := e3 _ _ hI.hc, ab := hlt
              cur := fun t ht ht' => by rw [hr t ht]; exact hI.cur t (by linarith) ht'
              ls := ⟨a, _, e3 _ _ hI.ha, e2 _ _ k1, by linarith, hin, LS.mono e3 _ _ hl hI.ls⟩
              rs := RS.mono e3 _ _ (fun t ht => hr t (by linarith)) hI.rs }
            (fun _ => ⟨_, e2 _ _ k1, by linarith⟩) (fun _ => ?_) (fun _ => h3)
          · intro q hq
            rcases List.mem_cons.1 hq with rfl | hq
            · exact ⟨i, by rw [hx]; exact e3 _ _ hI.ha, by rw [hy]; exact e3 _ _ hI.hc, k2,
                e2 _ _ k1⟩
            · exact hI.hP.mono e3 q hq
          · cases Rs with
            | nil => trivial
            | cons q Rs => obtain ⟨z, g1, g2⟩ := h2; exact ⟨z, e3 _ _ g1, g2⟩
        · refine ih _ _ _ _ _ _ _ _ _ _ h.1 ρ1 H' (insert i S) a b ((R i).y + (R i).h)
            { fn := f1
              fresh := r1
              zero := e1 _ _ hI.zero
              one := e1 _ _ hI.one
              hP := ?_
              hF := (hI.hF.mono e1).cons (e1 _ _ hI.hc) k1 (by linarith)
              cov := hcov, Hn := hHn, H0 := hH0, card := hcard
              ha := e1 _ _ hI.ha, hb := e1 _ _ hI.hb, hc := k1, ab := hab
              cur := fun t ht ht' => hin t ht (by linarith)
              ls := LS.mono e1 _ _ hl hI.ls
              rs := RS.mono e1 _ _ (fun t ht => hr t (by linarith)) hI.rs }
            (by omega) (by omega) (by omega)
          intro q hq
          rcases List.mem_cons.1 hq with rfl | hq
          · exact ⟨i, by rw [hx]; exact e1 _ _ hI.ha, by rw [hy]; exact e1 _ _ hI.hc,
              by rw [heq]; exact e1 _ _ hI.hb, k1⟩
          · exact hI.hP.mono e1 q hq

/-- in every tiling one of the recognised patterns occurs -/
theorem no_tiling {n : ℝ} {R : Fin 7 → Rect} (hT : Til n R)
    (hleaf : ∀ ρ P, Fn ρ → ρ 0 0 → ρ 1 n → PR R ρ P → leafC P = true → False) : False := by
  have hn := hT.npos
  refine sound hT hleaf 60 3 7 2 [] [] 0 1 0 [] [] run_ok
    (fun s v => (s = 0 ∧ v = 0) ∨ (s = 1 ∧ v = n)) (fun _ => 0) ∅ 0 n 0
    { fn := ?_, fresh := ?_, zero := by simp, one := by simp, hP := by simp [PR]
      hF := by simp [FR]
      cov := fun u v _ _ hv _ => by simp [hv]
      Hn := fun _ => hn.le, H0 := fun _ => le_rfl, card := by simp
      ha := by simp, hb := by simp, hc := by simp, ab := hn, cur := fun _ _ _ => rfl
      ls := rfl, rs := rfl } (fun _ => trivial) (fun _ => trivial) (fun _ => hn)
  · rintro s a b (⟨h1, h2⟩ | ⟨h1, h2⟩) (⟨h3, h4⟩ | ⟨h3, h4⟩)
    · rw [h2, h4]
    · omega
    · omega
    · rw [h2, h4]
  · rintro s v (⟨h1, _⟩ | ⟨h1, _⟩) <;> omega

/-! ### The recognised patterns cannot occur when the defect is at most 279 and `n` is large -/

/-- sides at least `1000`, areas within `279`, pairwise noncongruent -/
structure Nice (Q : Fin 7 → Rect) : Prop where
  big : ∀ i, 1000 ≤ (Q i).w ∧ 1000 ≤ (Q i).h
  near : ∀ i j, (Q i).area ≤ (Q j).area + 279
  nc : ∀ i j, i ≠ j → ¬ (Q i).Congruent (Q j)

/-- a coordinate, possibly reflected -/
noncomputable def cv (n : ℝ) (f : Bool) (v : ℝ) : ℝ := bif f then n - v else v

/-- image of a rectangle under a symmetry of the square -/
noncomputable def tr (n : ℝ) (fx fy sw : Bool) (r : Rect) : Rect :=
  bif sw then ⟨bif fx then n - (r.y + r.h) else r.y, bif fy then n - (r.x + r.w) else r.x, r.h, r.w⟩
  else ⟨bif fx then n - (r.x + r.w) else r.x, bif fy then n - (r.y + r.h) else r.y, r.w, r.h⟩

theorem Nice.tr {Q : Fin 7 → Rect} (h : Nice Q) (n : ℝ) (fx fy sw : Bool) :
    Nice (fun i => tr n fx fy sw (Q i)) := by
  cases sw
  · exact ⟨fun i => h.big i, fun i j => h.near i j, fun i j hij => h.nc i j hij⟩
  · refine ⟨fun i => ⟨(h.big i).2, (h.big i).1⟩, fun i j => ?_, fun i j hij hc => h.nc i j hij ?_⟩
    · have := h.near i j
      simp only [Rect.area, Swarm.tr, Bool.cond_true] at this ⊢
      rw [Nat.mul_comm (Q i).h, Nat.mul_comm (Q j).h]; exact this
    · simp only [Rect.Congruent, Swarm.tr, Bool.cond_true] at hc ⊢
      tauto

theorem rmem_iff {P : List SR} {q : SR} (h : rmem P q = true) : q ∈ P := by
  simp only [rmem, List.any_eq_true, req, Bool.and_eq_true] at h
  obtain ⟨b, hb, h1, h2, h3, h4⟩ := h
  have : q = b := by
    ext
    · exact Nat.eq_of_beq_eq_true h1
    · exact Nat.eq_of_beq_eq_true h2
    · exact Nat.eq_of_beq_eq_true h3
    · exact Nat.eq_of_beq_eq_true h4
  exact this ▸ hb

/-- `PR` for a function `V` interpreting the symbols -/
def PV (R : Fin 7 → Rect) (V : ℕ → ℝ) (P : List SR) : Prop :=
  ∀ q ∈ P, ∃ i, (R i).x = V q.1 ∧ (R i).y = V q.2.1 ∧ (R i).x + (R i).w = V q.2.2.1 ∧
    (R i).y + (R i).h = V q.2.2.2

theorem mk_tile {n : ℝ} {R : Fin 7 → Rect} {V : ℕ → ℝ} {P : List SR} (hP : PV R V P)
    {fx fy sw : Bool} {X0 Y0 X1 Y1 : ℕ} (h : rmem P (mk fx fy sw X0 Y0 X1 Y1) = true) :
    ∃ i, (tr n fx fy sw (R i)).x = cv n fx (V X0) ∧ (tr n fx fy sw (R i)).y = cv n fy (V Y0) ∧
      (tr n fx fy sw (R i)).x + (tr n fx fy sw (R i)).w = cv n fx (V X1) ∧
      (tr n fx fy sw (R i)).y + (tr n fx fy sw (R i)).h = cv n fy (V Y1) := by
  obtain ⟨i, h1, h2, h3, h4⟩ := hP _ (rmem_iff h)
  refine ⟨i, ?_⟩
  cases fx <;> cases fy <;> cases sw <;>
    simp only [mk, tr, cv, Bool.cond_true, Bool.cond_false] at h1 h2 h3 h4 ⊢ <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem full_false {R : Fin 7 → Rect} (hN : Nice R) {V : ℕ → ℝ} {P : List SR} (hP : PV R V P)
    (h : fullC P = true) : False := by
  simp only [fullC, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true] at h
  obtain ⟨a, ha, b, hb, h⟩ := h
  obtain ⟨i, h1, h2, h3, h4⟩ := hP a ha
  obtain ⟨j, k1, k2, k3, k4⟩ := hP b hb
  have n1 := hN.near i j
  have n2 := hN.near j i
  obtain ⟨b1, b2⟩ := hN.big i
  obtain ⟨b3, b4⟩ := hN.big j
  have b1' : (1000 : ℝ) ≤ (R i).w := by exact_mod_cast b1
  have b2' : (1000 : ℝ) ≤ (R i).h := by exact_mod_cast b2
  simp only [Rect.area] at n1 n2
  rcases h with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
  · rw [Nat.eq_of_beq_eq_true e1] at h3
    rw [Nat.eq_of_beq_eq_true e2] at h2
    rw [Nat.eq_of_beq_eq_true e3] at h4
    have hij : i ≠ j := by rintro rfl; linarith
    have hh : (R i).h = (R j).h := by
      have : ((R i).h : ℝ) = (R j).h := by linarith
      exact_mod_cast this
    have hw : (R i).w ≠ (R j).w := fun hw => hN.nc i j hij (Or.inl ⟨hw, hh⟩)
    rw [hh] at n1 n2
    rcases Nat.lt_or_gt_of_ne hw with hlt | hlt <;> nlinarith
  · rw [Nat.eq_of_beq_eq_true e1] at h4
    rw [Nat.eq_of_beq_eq_true e2] at h1
    rw [Nat.eq_of_beq_eq_true e3] at h3
    have hij : i ≠ j := by rintro rfl; linarith
    have hh : (R i).w = (R j).w := by
      have : ((R i).w : ℝ) = (R j).w := by linarith
      exact_mod_cast this
    have hw : (R i).h ≠ (R j).h := fun hw => hN.nc i j hij (Or.inl ⟨hh, hw⟩)
    rw [hh] at n1 n2
    rcases Nat.lt_or_gt_of_ne hw with hlt | hlt <;> nlinarith

theorem pinZ (wA hA wB hB wC hC wD hD : ℤ) (a1 : 1000 ≤ wA) (a2 : 1000 ≤ hA) (_b1 : 1000 ≤ wB)
    (b2 : 1000 ≤ hB) (c1 : 1000 ≤ wC) (c2 : 1000 ≤ hC) (d1 : 1000 ≤ wD) (d2 : 1000 ≤ hD)
    (hw : wA + wB = wD + wC) (hh : hA + hD = hB + hC)
    (n1 : wA * hA ≤ wC * hC + 279) (n2 : wC * hC ≤ wA * hA + 279)
    (n3 : wB * hB ≤ wD * hD + 279) (n4 : wD * hD ≤ wB * hB + 279) : wA = wC ∧ hA = hC := by
  obtain ⟨s, rfl⟩ : ∃ s, wA = wC + s := ⟨wA - wC, by ring⟩
  obtain ⟨t, rfl⟩ : ∃ t, hA = hC + t := ⟨hA - hC, by ring⟩
  obtain rfl : wD = wB + s := by linarith
  obtain rfl : hB = hD + t := by linarith
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · exfalso
    rcases le_or_gt t 0 with ht | ht
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ -t) (by linarith : (0:ℤ) ≤ wC + s),
        mul_le_mul_of_nonneg_left c2 (by linarith : (0:ℤ) ≤ -s)]
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ t) (by linarith : (0:ℤ) ≤ wB),
        mul_le_mul_of_nonneg_left d2 (by linarith : (0:ℤ) ≤ -s)]
  · rcases lt_trichotomy t 0 with ht | rfl | ht
    · exfalso; nlinarith
    · exact ⟨by ring, by ring⟩
    · exfalso; nlinarith
  · exfalso
    rcases le_or_gt 0 t with ht | ht
    · nlinarith [mul_nonneg ht (by linarith : (0:ℤ) ≤ wC + s),
        mul_le_mul_of_nonneg_left c2 (by linarith : (0:ℤ) ≤ s)]
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ -t) (by linarith : (0:ℤ) ≤ wB),
        mul_le_mul_of_nonneg_left d2 (by linarith : (0:ℤ) ≤ s)]

theorem pin_core {Q : Fin 7 → Rect} (hN : Nice Q) {x0 x1 x2 x3 y0 y1 y2 y3 : ℝ} {iA iB iC iD : Fin 7}
    (hA : (Q iA).x = x0 ∧ (Q iA).y = y0 ∧ (Q iA).x + (Q iA).w = x2 ∧ (Q iA).y + (Q iA).h = y1)
    (hB : (Q iB).x = x2 ∧ (Q iB).y = y0 ∧ (Q iB).x + (Q iB).w = x3 ∧ (Q iB).y + (Q iB).h = y2)
    (hD : (Q iD).x = x0 ∧ (Q iD).y = y1 ∧ (Q iD).x + (Q iD).w = x1 ∧ (Q iD).y + (Q iD).h = y3)
    (hC : (Q iC).x = x1 ∧ (Q iC).y = y2 ∧ (Q iC).x + (Q iC).w = x3 ∧ (Q iC).y + (Q iC).h = y3) :
    False := by
  obtain ⟨a1, a2, a3, a4⟩ := hA
  obtain ⟨b1, b2, b3, b4⟩ := hB
  obtain ⟨c1, c2, c3, c4⟩ := hC
  obtain ⟨d1, d2, d3, d4⟩ := hD
  have hB' : (1000 : ℝ) ≤ (Q iB).h := by exact_mod_cast (hN.big iB).2
  have hne : iA ≠ iC := by rintro rfl; linarith
  have ew : ((Q iA).w : ℤ) + (Q iB).w = (Q iD).w + (Q iC).w := by
    have : ((Q iA).w : ℝ) + (Q iB).w = (Q iD).w + (Q iC).w := by linarith
    exact_mod_cast this
  have eh : ((Q iA).h : ℤ) + (Q iD).h = (Q iB).h + (Q iC).h := by
    have : ((Q iA).h : ℝ) + (Q iD).h = (Q iB).h + (Q iC).h := by linarith
    exact_mod_cast this
  have bg : ∀ i, (1000 : ℤ) ≤ (Q i).w ∧ (1000 : ℤ) ≤ (Q i).h := fun i => by
    exact_mod_cast hN.big i
  have nr : ∀ i j, ((Q i).w : ℤ) * (Q i).h ≤ (Q j).w * (Q j).h + 279 := fun i j => by
    exact_mod_cast hN.near i j
  obtain ⟨h1, h2⟩ := pinZ _ _ _ _ _ _ _ _ (bg iA).1 (bg iA).2 (bg iB).1 (bg iB).2 (bg iC).1 (bg iC).2
    (bg iD).1 (bg iD).2 ew eh (nr iA iC) (nr iC iA) (nr iB iD) (nr iD iB)
  exact hN.nc iA iC hne (Or.inl ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩)

theorem pin_false {R : Fin 7 → Rect} (hN : Nice R) {V : ℕ → ℝ} {P : List SR} (hP : PV R V P)
    (fx : Bool) (h : pinC P fx = true) : False := by
  simp only [pinC, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨A, _, hA, C, _, hB, hD, hC⟩ := h
  obtain ⟨iA, hA⟩ := mk_tile (n := 0) hP hA
  obtain ⟨iB, hB⟩ := mk_tile (n := 0) hP hB
  obtain ⟨iC, hC⟩ := mk_tile (n := 0) hP hC
  obtain ⟨iD, hD⟩ := mk_tile (n := 0) hP hD
  exact pin_core (hN.tr 0 fx false false) hA hB hD hC

theorem symZ (w1 h1 w2 h2 w3 h3 w4 h4 w5 h5 w6 h6 : ℤ)
    (a1 : 1000 ≤ w1) (a2 : 1000 ≤ h1) (b1 : 1000 ≤ w2) (b2 : 1000 ≤ h2) (c1 : 1000 ≤ w3)
    (c2 : 1000 ≤ h3) (d1 : 1000 ≤ w4) (d2 : 1000 ≤ h4) (e1 : 1000 ≤ w5) (e2 : 1000 ≤ h5)
    (f1 : 1000 ≤ w6) (f2 : 1000 ≤ h6)
    -- 1 = bottom left, 2 = bottom right, 3 = top left, 4 = top right, 5 = lower, 6 = upper middle
    (k1 : w1 + w2 = w3 + w4) (k2 : w1 + w6 = w3 + w5) (k3 : h1 + h5 = h2) (k4 : h3 + h6 = h4)
    (n1 : w1 * h1 ≤ w3 * h3 + 279) (n2 : w3 * h3 ≤ w1 * h1 + 279)
    (n3 : w2 * h2 ≤ w4 * h4 + 279) (n4 : w4 * h4 ≤ w2 * h2 + 279)
    (n5 : w5 * h5 ≤ w6 * h6 + 279) (n6 : w6 * h6 ≤ w5 * h5 + 279) : w1 = w3 ∧ h1 = h3 := by
  obtain ⟨s, rfl⟩ : ∃ s, w1 = w3 + s := ⟨w1 - w3, by ring⟩
  obtain rfl : w4 = w2 + s := by linarith
  obtain rfl : w5 = w6 + s := by linarith
  obtain ⟨u, rfl⟩ : ∃ u, h1 = h3 + u := ⟨h1 - h3, by ring⟩
  obtain ⟨t, rfl⟩ : ∃ t, h5 = h6 + t := ⟨h5 - h6, by ring⟩
  subst k3 k4
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · exfalso
    have hu : 0 < u := by
      by_contra hu
      nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ -u) (by linarith : (0:ℤ) ≤ w3 + s),
        mul_le_mul_of_nonneg_left c2 (by linarith : (0:ℤ) ≤ -s)]
    have ht : 0 < t := by
      by_contra ht
      nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ -t) (by linarith : (0:ℤ) ≤ w6 + s),
        mul_le_mul_of_nonneg_left f2 (by linarith : (0:ℤ) ≤ -s)]
    nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ u + t) (by linarith : (0:ℤ) ≤ w2),
      mul_le_mul_of_nonneg_left d2 (by linarith : (0:ℤ) ≤ -s)]
  · rcases lt_trichotomy u 0 with ht | rfl | ht
    · exfalso; nlinarith
    · exact ⟨by ring, by ring⟩
    · exfalso; nlinarith
  · exfalso
    have hu : u < 0 := by
      by_contra hu
      nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ u) (by linarith : (0:ℤ) ≤ w3 + s),
        mul_le_mul_of_nonneg_left c2 (by linarith : (0:ℤ) ≤ s)]
    have ht : t < 0 := by
      by_contra ht
      nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ t) (by linarith : (0:ℤ) ≤ w6 + s),
        mul_le_mul_of_nonneg_left f2 (by linarith : (0:ℤ) ≤ s)]
    nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ -(u + t)) (by linarith : (0:ℤ) ≤ w2),
      mul_le_mul_of_nonneg_left d2 (by linarith : (0:ℤ) ≤ s)]

theorem sym_false {n : ℝ} {R : Fin 7 → Rect} (hN : Nice R) {V : ℕ → ℝ} (V0 : V 0 = 0) (V1 : V 1 = n)
    {P : List SR} (hP : PV R V P) (fx sw : Bool) (h : symC P fx sw = true) : False := by
  simp only [symC, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨A, _, h1, B, _, h2, C, _, h6, h3, h4, h5⟩ := h
  have z0 : cv n fx (V (bif fx then 1 else 0)) = 0 := by cases fx <;> simp [cv, V0, V1]
  have z1 : cv n fx (V (bif fx then 0 else 1)) = n := by cases fx <;> simp [cv, V0, V1]
  obtain ⟨i1, a1, a2, a3, a4⟩ := mk_tile (n := n) hP h1
  obtain ⟨i2, b1, b2, b3, b4⟩ := mk_tile (n := n) hP h2
  obtain ⟨i3, c1, c2, c3, c4⟩ := mk_tile (n := n) hP h3
  obtain ⟨i4, d1, d2, d3, d4⟩ := mk_tile (n := n) hP h4
  obtain ⟨i5, e1, e2, e3, e4⟩ := mk_tile (n := n) hP h5
  obtain ⟨i6, f1, f2, f3, f4⟩ := mk_tile (n := n) hP h6
  have hQ := hN.tr n fx false sw
  rw [z0] at a1 c1
  rw [z1] at b3 d3
  generalize hQe : (fun i => tr n fx false sw (R i)) = Q at hQ
  have hQe' : ∀ i, tr n fx false sw (R i) = Q i := fun i => congrFun hQe i
  simp only [hQe'] at a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 d1 d2 d3 d4 e1 e2 e3 e4 f1 f2 f3 f4
  have bg : ∀ i, (1000 : ℤ) ≤ (Q i).w ∧ (1000 : ℤ) ≤ (Q i).h := fun i => by
    exact_mod_cast hQ.big i
  have bg' : ∀ i, (1000 : ℝ) ≤ (Q i).h := fun i => by exact_mod_cast (hQ.big i).2
  have nr : ∀ i j, ((Q i).w : ℤ) * (Q i).h ≤ (Q j).w * (Q j).h + 279 := fun i j => by
    exact_mod_cast hQ.near i j
  have k1 : ((Q i1).w : ℤ) + (Q i2).w = (Q i3).w + (Q i4).w := by
    have : ((Q i1).w : ℝ) + (Q i2).w = (Q i3).w + (Q i4).w := by linarith
    exact_mod_cast this
  have k2 : ((Q i1).w : ℤ) + (Q i6).w = (Q i3).w + (Q i5).w := by
    have : ((Q i1).w : ℝ) + (Q i6).w = (Q i3).w + (Q i5).w := by linarith
    exact_mod_cast this
  have k3 : ((Q i1).h : ℤ) + (Q i5).h = (Q i2).h := by
    have : ((Q i1).h : ℝ) + (Q i5).h = (Q i2).h := by linarith
    exact_mod_cast this
  have k4 : ((Q i3).h : ℤ) + (Q i6).h = (Q i4).h := by
    have : ((Q i3).h : ℝ) + (Q i6).h = (Q i4).h := by linarith
    exact_mod_cast this
  have hne : i1 ≠ i3 := by
    rintro rfl
    linarith [bg' i1, bg' i5, bg' i6]
  obtain ⟨r1, r2⟩ := symZ _ _ _ _ _ _ _ _ _ _ _ _ (bg i1).1 (bg i1).2 (bg i2).1 (bg i2).2 (bg i3).1
    (bg i3).2 (bg i4).1 (bg i4).2 (bg i5).1 (bg i5).2 (bg i6).1 (bg i6).2 k1 k2 k3 k4
    (nr i1 i3) (nr i3 i1) (nr i2 i4) (nr i4 i2) (nr i5 i6) (nr i6 i5)
  exact hQ.nc i1 i3 hne (Or.inl ⟨by exact_mod_cast r1, by exact_mod_cast r2⟩)

/-! #### The Blanche Descartes layout -/

/-- the deviations of the two sides from an exact solution have product at most `279² / M` -/
theorem dev_up {W H u v M : ℝ} (hW : 0 < W) (hH : 0 < H) (hM : W * H = M)
    (hw : 0 < W + u) (hh : 0 < H + v) (h1 : (W + u) * (H + v) ≤ M + 279)
    (h2 : M - 279 ≤ (W + u) * (H + v)) : u * v * M ≤ 279 ^ 2 := by
  have hM0 : 0 < M := hM ▸ mul_pos hW hH
  rcases le_or_gt (u * v) 0 with h | h
  · nlinarith
  have e : u * H + v * W + u * v = (W + u) * (H + v) - M := by rw [← hM]; ring
  have e2 : (u * H) * (v * W) = u * v * M := by rw [← hM]; ring
  rcases lt_or_ge 0 u with hu | hu
  · have hv : 0 < v := by by_contra hv; nlinarith
    have p1 := mul_pos hu hH
    have p2 := mul_pos hv hW
    nlinarith
  · have hu : u < 0 := lt_of_le_of_ne hu (by rintro rfl; simp at h)
    have hv : v < 0 := by by_contra hv; nlinarith
    have p1 : 0 < (-u) * (H + v) := mul_pos (by linarith) hh
    have p2 : 0 < (-v) * (W + u) := mul_pos (by linarith) hw
    have p3 : 0 < -(u * H) := by nlinarith
    have p4 : 0 < -(v * W) := by nlinarith
    -- x = -uH, y = -vW satisfy uv < x, uv < y, x + y ≤ 279 + uv
    have q1 : u * v < -(u * H) := by nlinarith
    have q2 : u * v < -(v * W) := by nlinarith
    have q3 : -(u * H) - (v * W) ≤ 279 + u * v := by linarith
    have q4 : -(u * H) ≤ 279 := by linarith
    have q5 : -(v * W) ≤ 279 := by linarith
    nlinarith [mul_le_mul q4 q5 p4.le (by norm_num : (0:ℝ) ≤ 279)]

theorem dev_bd {W H u v M : ℝ} (hM : W * H = M) (hM1 : 10 ^ 6 ≤ M)
    (h1 : (W + u) * (H + v) ≤ M + 279) (h2 : M - 279 ≤ (W + u) * (H + v))
    (h3 : u * v * M ≤ 279 ^ 2) (h4 : -(6 * 279 ^ 2) ≤ u * v * M) :
    |u * H| ≤ 1000 ∧ |v * W| ≤ 1000 := by
  have e : u * H + v * W + u * v = (W + u) * (H + v) - M := by rw [← hM]; ring
  have e2 : (u * H) * (v * W) = u * v * M := by rw [← hM]; ring
  have b1 : u * v ≤ 1 := by nlinarith
  have b2 : -1 ≤ u * v := by nlinarith
  have s1 : u * H + v * W ≤ 280 := by linarith
  have s2 : -280 ≤ u * H + v * W := by linarith
  have s3 : (u * H - v * W) ^ 2 ≤ 1400 ^ 2 := by
    have : (u * H + v * W) ^ 2 ≤ 280 ^ 2 := sq_le_sq' (by linarith) s1
    nlinarith
  obtain ⟨t1, t2⟩ := abs_le_of_sq_le_sq' s3 (by norm_num)
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- divide by a side of length at least `n / 7` -/
theorem dev_small {n H u c : ℝ} (hn : 10 ^ 6 ≤ n) (hc : 1 / 7 ≤ c) (hH : H = c * n)
    (h : |u * H| ≤ 1000) : |u| < 1 / 100 := by
  have h0 : n / 7 ≤ H := by rw [hH]; nlinarith
  have hp : 0 < H := by linarith
  rw [abs_mul, abs_of_pos hp] at h
  by_contra hu
  push Not at hu
  nlinarith

theorem sq19 (x q : ℤ) (hq : 0 < q) : x ^ 2 ≠ 19 * q ^ 2 := by
  intro h
  have hi : Irrational (√((19 : ℕ) : ℝ)) := Nat.Prime.irrational_sqrt (by norm_num)
  apply hi
  refine ⟨|(x : ℚ) / q|, ?_⟩
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have h' : (x : ℝ) ^ 2 = 19 * (q : ℝ) ^ 2 := by exact_mod_cast h
  push_cast
  rw [← Real.sqrt_sq_eq_abs]
  congr 1
  rw [div_pow, h']; field_simp

theorem int_zero (z : ℤ) (h : |(z : ℝ)| < 1) : z = 0 := by
  have : |z| < 1 := by exact_mod_cast h
  exact Int.abs_lt_one_iff.1 this

/-- the integer points on the rational plane through the exact solution -/
theorem lattice {n a b d e f A5 A1 : ℤ} (hn : 0 < n) (r1 : 5 * b - 2 * n = 0)
    (r2 : 21 * (e - d) - 5 * n = 0) (r3 : 21 * d - 15 * a - n = 0)
    (r4 : 14 * f + 15 * a - 14 * n = 0) (h5 : A5 = (b - a) * (f - d)) (h1 : A1 = a * f)
    (n1 : A5 ≤ A1 + 279) (n2 : A1 ≤ A5 + 279) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 105 * q := ⟨3 * b - 5 * (e - d), by linarith⟩
  obtain ⟨t, ht⟩ : ∃ t, a = 14 * t := ⟨105 * q - f - a, by linarith⟩
  have hb : b = 42 * q := by linarith
  have hd2 : d = 10 * t + 5 * q := by linarith
  have hf : f = 105 * q - 15 * t := by linarith
  have hq0 : 0 < q := by linarith
  have E : A5 - A1 = 280 * (15 * q ^ 2 - 14 * q * t + 2 * t ^ 2) := by
    rw [h5, h1, hb, hd2, hf, ht]; ring
  have E0 : 15 * q ^ 2 - 14 * q * t + 2 * t ^ 2 = 0 := by
    generalize 15 * q ^ 2 - 14 * q * t + 2 * t ^ 2 = z at E ⊢
    omega
  exact sq19 (2 * t - 7 * q) q hq0 (by linear_combination 2 * E0)

set_option maxHeartbeats 400000 in
theorem blaZ (n a b c d e f : ℤ) (hn : 10 ^ 6 ≤ n) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hcn : c < n) (hd : 0 < d) (hde : d < e) (hef : e < f) (hfn : f < n) (A : Fin 7 → ℤ)
    (hA0 : A 0 = (n - a) * d) (hA1 : A 1 = a * f) (hA2 : A 2 = c * (n - f))
    (hA3 : A 3 = (n - c) * (n - e)) (hA4 : A 4 = (n - b) * (e - d))
    (hA5 : A 5 = (b - a) * (f - d)) (hA6 : A 6 = (c - b) * (f - e))
    (hnear : ∀ i j, A i ≤ A j + 279) : False := by
  have hn0 : 0 < n := by linarith
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 2 = 19 := ⟨√19, Real.sqrt_nonneg _, Real.sq_sqrt (by norm_num)⟩
  have s1 : 4.35 < s := by nlinarith
  have s2 : s < 4.36 := by nlinarith
  have hsum : A 0 + A 1 + A 2 + A 3 + A 4 + A 5 + A 6 = n ^ 2 := by
    rw [hA0, hA1, hA2, hA3, hA4, hA5, hA6]; ring
  have hup : ∀ i, 7 * A i ≤ n ^ 2 + 7 * 279 := fun i => by
    linarith [hnear i 0, hnear i 1, hnear i 2, hnear i 3, hnear i 4, hnear i 5, hnear i 6]
  have hlo : ∀ i, n ^ 2 - 7 * 279 ≤ 7 * A i := fun i => by
    linarith [hnear 0 i, hnear 1 i, hnear 2 i, hnear 3 i, hnear 4 i, hnear 5 i, hnear 6 i]
  have hup' : ∀ i, (A i : ℝ) ≤ (n : ℝ) ^ 2 / 7 + 279 := fun i => by
    have : (7 : ℝ) * A i ≤ (n : ℝ) ^ 2 + 7 * 279 := by exact_mod_cast hup i
    linarith
  have hlo' : ∀ i, (n : ℝ) ^ 2 / 7 - 279 ≤ (A i : ℝ) := fun i => by
    have : (n : ℝ) ^ 2 - 7 * 279 ≤ (7 : ℝ) * A i := by exact_mod_cast hlo i
    linarith
  have hnR : (10 : ℝ) ^ 6 ≤ n := by exact_mod_cast hn
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  have hbc' : (b : ℝ) < c := by exact_mod_cast hbc
  have hcn' : (c : ℝ) < n := by exact_mod_cast hcn
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hde' : (d : ℝ) < e := by exact_mod_cast hde
  have hef' : (e : ℝ) < f := by exact_mod_cast hef
  have hfn' : (f : ℝ) < n := by exact_mod_cast hfn
  have hA0' : (A 0 : ℝ) = (n - a) * d := by exact_mod_cast hA0
  have hA1' : (A 1 : ℝ) = a * f := by exact_mod_cast hA1
  have hA2' : (A 2 : ℝ) = c * (n - f) := by exact_mod_cast hA2
  have hA3' : (A 3 : ℝ) = (n - c) * (n - e) := by exact_mod_cast hA3
  have hA4' : (A 4 : ℝ) = (n - b) * (e - d) := by exact_mod_cast hA4
  have hA5' : (A 5 : ℝ) = (b - a) * (f - d) := by exact_mod_cast hA5
  have hA6' : (A 6 : ℝ) = (c - b) * (f - e) := by exact_mod_cast hA6
  clear hA0 hA1 hA2 hA3 hA4 hA6 hsum
  set N : ℝ := (n : ℝ) with hN
  have hN0 : 0 < N := by linarith
  obtain ⟨M, hM⟩ : ∃ M, M = N ^ 2 / 7 := ⟨_, rfl⟩
  have hM1 : 10 ^ 6 ≤ M := by rw [hM]; nlinarith
  rw [← hM] at hup' hlo'
  -- the exact solution
  have key : ∀ (i : Fin 7) (W H w h : ℝ), 0 < W → 0 < H → W * H = M → 0 < w → 0 < h →
      (A i : ℝ) = w * h → (w - W) * (h - H) * M ≤ 279 ^ 2 ∧
      (-(6 * 279 ^ 2) ≤ (w - W) * (h - H) * M → |(w - W) * H| ≤ 1000 ∧ |(h - H) * W| ≤ 1000) := by
    intro i W H w h hW hH hWH hw hh hAi
    have h1 : (W + (w - W)) * (H + (h - H)) ≤ M + 279 := by
      have := hup' i; rw [hAi] at this; linarith
    have h2 : M - 279 ≤ (W + (w - W)) * (H + (h - H)) := by
      have := hlo' i; rw [hAi] at this; linarith
    have h3 := dev_up hW hH hWH (by linarith) (by linarith) h1 h2
    exact ⟨h3, fun h4 => dev_bd hWH hM1 h1 h2 h3 h4⟩
  have P : ∀ x : ℝ, 0 < x → 0 < x * N := fun x hx => mul_pos hx hN0
  obtain ⟨u0, v0⟩ := key 0 ((8 + s) / 15 * N) ((8 - s) / 21 * N) _ _ (P _ (by linarith)) (P _ (by linarith))
    (by rw [hM]; linear_combination (-N ^ 2 / 315) * hs) (by linarith) hd' hA0'
  obtain ⟨u1, v1⟩ := key 1 ((7 - s) / 15 * N) ((7 + s) / 14 * N) _ _ (P _ (by linarith)) (P _ (by linarith))
    (by rw [hM]; linear_combination (-N ^ 2 / 210) * hs) ha' (by linarith) hA1'
  obtain ⟨u2, v2⟩ := key 2 ((7 + s) / 15 * N) ((7 - s) / 14 * N) _ _ (P _ (by linarith)) (P _ (by linarith))
    (by rw [hM]; linear_combination (-N ^ 2 / 210) * hs) (by linarith) (by linarith) hA2'
  obtain ⟨u3, v3⟩ := key 3 ((8 - s) / 15 * N) ((8 + s) / 21 * N) _ _ (P _ (by linarith)) (P _ (by linarith))
    (by rw [hM]; linear_combination (-N ^ 2 / 315) * hs) (by linarith) (by linarith) hA3'
  obtain ⟨u4, v4⟩ := key 4 (3 / 5 * N) (5 / 21 * N) _ _ (P _ (by norm_num)) (P _ (by norm_num))
    (by rw [hM]; ring) (by linarith) (by linarith) hA4'
  obtain ⟨u5, v5⟩ := key 5 ((s - 1) / 15 * N) ((5 + 5 * s) / 42 * N) _ _ (P _ (by linarith)) (P _ (by linarith))
    (by rw [hM]; linear_combination (N ^ 2 / 126) * hs) (by linarith) (by linarith) hA5'
  obtain ⟨u6, v6⟩ := key 6 ((1 + s) / 15 * N) ((5 * s - 5) / 42 * N) _ _ (P _ (by linarith)) (P _ (by linarith))
    (by rw [hM]; linear_combination (N ^ 2 / 126) * hs) (by linarith) (by linarith) hA6'
  -- the products of the deviations add up to zero
  have hz : ((N - a) - (8 + s) / 15 * N) * (d - (8 - s) / 21 * N) * M +
      (a - (7 - s) / 15 * N) * (f - (7 + s) / 14 * N) * M +
      (c - (7 + s) / 15 * N) * ((N - f) - (7 - s) / 14 * N) * M +
      ((N - c) - (8 - s) / 15 * N) * ((N - e) - (8 + s) / 21 * N) * M +
      ((N - b) - 3 / 5 * N) * ((e - d) - 5 / 21 * N) * M +
      ((b - a) - (s - 1) / 15 * N) * ((f - d) - (5 + 5 * s) / 42 * N) * M +
      ((c - b) - (1 + s) / 15 * N) * ((f - e) - (5 * s - 5) / 42 * N) * M = 0 := by ring
  obtain ⟨x0, y0⟩ := v0 (by linarith)
  obtain ⟨x1, y1⟩ := v1 (by linarith)
  obtain ⟨x2, y2⟩ := v2 (by linarith)
  obtain ⟨x4, y4⟩ := v4 (by linarith)
  have da := dev_small hnR (by linarith : (1:ℝ) / 7 ≤ (7 + s) / 14) rfl x1
  have df := dev_small hnR (by linarith : (1:ℝ) / 7 ≤ (7 - s) / 15) rfl y1
  have dc := dev_small hnR (by linarith : (1:ℝ) / 7 ≤ (7 - s) / 14) rfl x2
  have dd := dev_small hnR (by linarith : (1:ℝ) / 7 ≤ (8 + s) / 15) rfl y0
  have db := dev_small hnR (by norm_num : (1:ℝ) / 7 ≤ 5 / 21) rfl x4
  have de := dev_small hnR (by norm_num : (1:ℝ) / 7 ≤ 3 / 5) rfl y4
  rw [abs_lt] at da df dc dd db de
  have r1 : 5 * b - 2 * n = 0 := int_zero _ (by
    push_cast; rw [← hN, abs_lt]; constructor <;> linarith [db.1, db.2])
  have r2 : 21 * (e - d) - 5 * n = 0 := int_zero _ (by
    push_cast; rw [← hN, abs_lt]; constructor <;> linarith [de.1, de.2])
  have r3 : 21 * d - 15 * a - n = 0 := int_zero _ (by
    push_cast; rw [← hN, abs_lt]; constructor <;> linarith [da.1, da.2, dd.1, dd.2])
  have r4 : 14 * f + 15 * a - 14 * n = 0 := int_zero _ (by
    push_cast; rw [← hN, abs_lt]; constructor <;> linarith [da.1, da.2, df.1, df.2])
  exact lattice hn0 r1 r2 r3 r4 hA5 (by exact_mod_cast hA1') (hnear 5 1) (hnear 1 5)

theorem bla_false {n : ℕ} (hn : 10 ^ 6 ≤ n) {R : Fin 7 → Rect} (hN : Nice R) {V : ℕ → ℝ}
    (V0 : V 0 = 0) (V1 : V 1 = n) {P : List SR} (hP : PV R V P) (fx fy sw : Bool)
    (h : blaC P fx fy sw = true) : False := by
  simp only [blaC, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨A, _, h2, B, _, h6, C, _, h4, h1, h3, h5, h7⟩ := h
  have z0 : ∀ g : Bool, cv n g (V (bif g then 1 else 0)) = 0 := by
    intro g; cases g <;> simp [cv, V0, V1]
  have z1 : ∀ g : Bool, cv n g (V (bif g then 0 else 1)) = n := by
    intro g; cases g <;> simp [cv, V0, V1]
  obtain ⟨i1, a1, a2, a3, a4⟩ := mk_tile (n := n) hP h1
  obtain ⟨i2, b1, b2, b3, b4⟩ := mk_tile (n := n) hP h2
  obtain ⟨i3, c1, c2, c3, c4⟩ := mk_tile (n := n) hP h3
  obtain ⟨i4, d1, d2, d3, d4⟩ := mk_tile (n := n) hP h4
  obtain ⟨i5, e1, e2, e3, e4⟩ := mk_tile (n := n) hP h5
  obtain ⟨i6, f1, f2, f3, f4⟩ := mk_tile (n := n) hP h6
  obtain ⟨i7, g1, g2, g3, g4⟩ := mk_tile (n := n) hP h7
  have hQ := hN.tr n fx fy sw
  simp only [z0, z1] at a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 d1 d2 d3 d4 e1 e2 e3 e4 f1 f2 f3 f4 g1 g2 g3 g4
  generalize hQe : (fun i => tr n fx fy sw (R i)) = Q at hQ
  have hQe' : ∀ i, tr n fx fy sw (R i) = Q i := fun i => congrFun hQe i
  simp only [hQe'] at a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 d1 d2 d3 d4 e1 e2 e3 e4 f1 f2 f3 f4 g1 g2 g3 g4
  have bg : ∀ i, (1000 : ℤ) ≤ (Q i).w ∧ (1000 : ℤ) ≤ (Q i).h := fun i => by
    exact_mod_cast hQ.big i
  have nr : ∀ i j, ((Q i).w : ℤ) * (Q i).h ≤ (Q j).w * (Q j).h + 279 := fun i j => by
    exact_mod_cast hQ.near i j
  have w1 : ((Q i1).w : ℤ) = n - (Q i2).w := by
    have : ((Q i1).w : ℝ) = n - (Q i2).w := by linarith
    exact_mod_cast this
  have w4 : ((Q i4).w : ℤ) = n - (Q i3).w := by
    have : ((Q i4).w : ℝ) = n - (Q i3).w := by linarith
    exact_mod_cast this
  have w5 : ((Q i5).w : ℤ) = n - ((Q i2).w + (Q i6).w) := by
    have : ((Q i5).w : ℝ) = n - ((Q i2).w + (Q i6).w) := by linarith
    exact_mod_cast this
  have w7 : ((Q i7).w : ℤ) = (Q i3).w - ((Q i2).w + (Q i6).w) := by
    have : ((Q i7).w : ℝ) = (Q i3).w - ((Q i2).w + (Q i6).w) := by linarith
    exact_mod_cast this
  have k3 : ((Q i3).h : ℤ) = n - (Q i2).h := by
    have : ((Q i3).h : ℝ) = n - (Q i2).h := by linarith
    exact_mod_cast this
  have k4 : ((Q i4).h : ℤ) = n - ((Q i1).h + (Q i5).h) := by
    have : ((Q i4).h : ℝ) = n - ((Q i1).h + (Q i5).h) := by linarith
    exact_mod_cast this
  have k6 : ((Q i6).h : ℤ) = (Q i2).h - (Q i1).h := by
    have : ((Q i6).h : ℝ) = (Q i2).h - (Q i1).h := by linarith
    exact_mod_cast this
  have k7 : ((Q i7).h : ℤ) = (Q i2).h - ((Q i1).h + (Q i5).h) := by
    have : ((Q i7).h : ℝ) = (Q i2).h - ((Q i1).h + (Q i5).h) := by linarith
    exact_mod_cast this
  let I : Fin 7 → Fin 7 := ![i1, i2, i3, i4, i5, i6, i7]
  refine blaZ n (Q i2).w ((Q i2).w + (Q i6).w) (Q i3).w (Q i1).h ((Q i1).h + (Q i5).h) (Q i2).h
    (by exact_mod_cast hn) (by linarith [(bg i2).1]) (by linarith [(bg i6).1])
    (by linarith [(bg i7).1]) (by linarith [(bg i4).1]) (by linarith [(bg i1).2])
    (by linarith [(bg i5).2]) (by linarith [(bg i7).2]) (by linarith [(bg i3).2])
    (fun j => ((Q (I j)).w : ℤ) * (Q (I j)).h) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun i j => nr _ _)
  · change ((Q i1).w : ℤ) * (Q i1).h = _; rw [w1]
  · rfl
  · change ((Q i3).w : ℤ) * (Q i3).h = _; rw [k3]
  · change ((Q i4).w : ℤ) * (Q i4).h = _; rw [w4, k4]
  · change ((Q i5).w : ℤ) * (Q i5).h = _; rw [w5]; ring
  · change ((Q i6).w : ℤ) * (Q i6).h = _; rw [k6]; ring
  · change ((Q i7).w : ℤ) * (Q i7).h = _; rw [w7, k7]

theorem whole_false {n : ℝ} {R : Fin 7 → Rect} (hT : Til n R) {V : ℕ → ℝ} (V0 : V 0 = 0)
    (V1 : V 1 = n) {P : List SR} (hP : PV R V P) (h : wholeC P = true) : False := by
  obtain ⟨i, h1, h2, h3, h4⟩ := hP _ (rmem_iff h)
  simp only [V0, V1] at h1 h2 h3 h4
  have : ∀ j, j = i := by
    intro j
    obtain ⟨s1, s2, s3, s4⟩ := hT.sub j
    obtain ⟨p1, p2⟩ := hT.pos j
    have p1' : (0 : ℝ) < (R j).w := by exact_mod_cast p1
    have p2' : (0 : ℝ) < (R j).h := by exact_mod_cast p2
    exact hT.disj j i (R j).x (R j).y ⟨le_rfl, by linarith, le_rfl, by linarith⟩
      ⟨by linarith, by linarith, by linarith, by linarith⟩
  have h01 := (this 0).trans (this 1).symm
  exact absurd h01 (by decide)

theorem leaf_false {n : ℕ} (hn : 10 ^ 6 ≤ n) {R : Fin 7 → Rect} (hT : Til n R) (hN : Nice R)
    (ρ : ℕ → ℝ → Prop) (P : List SR) (hf : Fn ρ) (h0 : ρ 0 0) (h1 : ρ 1 n) (hP : PR R ρ P)
    (h : leafC P = true) : False := by
  classical
  let V : ℕ → ℝ := fun s => if hs : ∃ v, ρ s v then hs.choose else 0
  have hV : ∀ s v, ρ s v → v = V s := by
    intro s v hs
    have hs' : ∃ v, ρ s v := ⟨v, hs⟩
    simp only [V, dite_eq_left hs']
    exact hf _ _ _ hs hs'.choose_spec
  have hPV : PV R V P := by
    intro q hq
    obtain ⟨i, a1, a2, a3, a4⟩ := hP q hq
    exact ⟨i, hV _ _ a1, hV _ _ a2, hV _ _ a3, hV _ _ a4⟩
  have V0 : V 0 = 0 := (hV _ _ h0).symm
  have V1 : V 1 = n := (hV _ _ h1).symm
  simp only [leafC, Bool.or_eq_true] at h
  rcases h with h | h | h | h | (h | h | h | h) | (h | h | h | h) | h | h | h | h
  · exact full_false hN hPV h
  · exact whole_false hT V0 V1 hPV h
  · exact pin_false hN hPV _ h
  · exact pin_false hN hPV _ h
  · exact sym_false hN V0 V1 hPV _ _ h
  · exact sym_false hN V0 V1 hPV _ _ h
  · exact sym_false hN V0 V1 hPV _ _ h
  · exact sym_false hN V0 V1 hPV _ _ h
  · exact bla_false hn hN V0 V1 hPV _ _ _ h
  · exact bla_false hn hN V0 V1 hPV _ _ _ h
  · exact bla_false hn hN V0 V1 hPV _ _ _ h
  · exact bla_false hn hN V0 V1 hPV _ _ _ h
  · exact bla_false hn hN V0 V1 hPV _ _ _ h
  · exact bla_false hn hN V0 V1 hPV _ _ _ h
  · exact bla_false hn hN V0 V1 hPV _ _ _ h
  · exact bla_false hn hN V0 V1 hPV _ _ _ h

/-! ### From closed regions to half-open tilings, and the lower bound -/

theorem interior_region (r : Rect) :
    interior r.region = Ioo r.x (r.x + r.w) ×ˢ Ioo r.y (r.y + r.h) := by
  rw [Rect.region, interior_prod_eq, interior_Icc, interior_Icc]

theorem til_of_mondrian {n : ℕ} (hn : 0 < n) {R : Fin 7 → Rect} (h : IsMondrian n R) :
    Til n R := by
  have hpos : ∀ i, (0 : ℝ) < (R i).w ∧ (0 : ℝ) < (R i).h := fun i => by exact_mod_cast h.pos i
  have hsq : ∀ i p, p ∈ (R i).region → p ∈ Icc (0 : ℝ) n ×ˢ Icc (0 : ℝ) n := fun i p hp => by
    rw [← h.cover]; exact mem_iUnion.2 ⟨i, hp⟩
  refine ⟨by exact_mod_cast hn, h.pos, fun i => ?_, fun a b a0 a1 b0 b1 => ?_, fun i j a b hi hj => ?_⟩
  · obtain ⟨p1, p2⟩ := hpos i
    have h1 := hsq i ((R i).x, (R i).y) ⟨⟨le_rfl, by simp⟩, ⟨le_rfl, by simp⟩⟩
    have h2 := hsq i ((R i).x + (R i).w, (R i).y + (R i).h)
      ⟨⟨by simp, le_rfl⟩, ⟨by simp, le_rfl⟩⟩
    exact ⟨h1.1.1, h2.1.2, h1.2.1, h2.2.2⟩
  · by_contra hc
    push Not at hc
    have hev : ∀ i, ∀ᶠ δ : ℝ in nhdsWithin 0 (Ioi 0), (a + δ, b + δ) ∉ (R i).region := by
      intro i
      have hi := hc i
      by_cases c1 : a < (R i).x
      · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 c1)] with δ hδ hm
        linarith [hm.1.1, hδ.2]
      by_cases c2 : (R i).x + (R i).w ≤ a
      · filter_upwards [self_mem_nhdsWithin] with δ hδ hm
        have hδ : (0 : ℝ) < δ := hδ
        linarith [hm.1.2]
      by_cases c3 : b < (R i).y
      · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 c3)] with δ hδ hm
        linarith [hm.2.1, hδ.2]
      by_cases c4 : (R i).y + (R i).h ≤ b
      · filter_upwards [self_mem_nhdsWithin] with δ hδ hm
        have hδ : (0 : ℝ) < δ := hδ
        linarith [hm.2.2]
      exact absurd ⟨not_lt.1 c1, not_le.1 c2, not_lt.1 c3, not_le.1 c4⟩ hi
    have hall := eventually_all.2 hev
    obtain ⟨δ, h1, h2, h3⟩ := (hall.and (Filter.Eventually.and (Ioo_mem_nhdsGT (sub_pos.2 a1))
      (Ioo_mem_nhdsGT (sub_pos.2 b1)) : ∀ᶠ δ : ℝ in nhdsWithin 0 (Ioi 0),
        δ ∈ Ioo 0 ((n : ℝ) - a) ∧ δ ∈ Ioo 0 ((n : ℝ) - b))).exists
    have : (a + δ, b + δ) ∈ ⋃ i, (R i).region := by
      rw [h.cover]
      exact ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩, ⟨by linarith [h3.1], by linarith [h3.2]⟩⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 this
    exact h1 i hi
  · by_contra hij
    have hd := h.disjoint i j hij
    rw [interior_region, interior_region] at hd
    obtain ⟨i1, i2, i3, i4⟩ := hi
    obtain ⟨j1, j2, j3, j4⟩ := hj
    obtain ⟨δ, h1, h2, h3, h4⟩ : ∃ δ : ℝ, δ ∈ Ioo 0 ((R i).x + (R i).w - a) ∧
        δ ∈ Ioo 0 ((R i).y + (R i).h - b) ∧ δ ∈ Ioo 0 ((R j).x + (R j).w - a) ∧
        δ ∈ Ioo 0 ((R j).y + (R j).h - b) := by
      have hh : ∀ᶠ δ : ℝ in nhdsWithin 0 (Ioi 0), δ ∈ Ioo 0 ((R i).x + (R i).w - a) ∧
        δ ∈ Ioo 0 ((R i).y + (R i).h - b) ∧ δ ∈ Ioo 0 ((R j).x + (R j).w - a) ∧
        δ ∈ Ioo 0 ((R j).y + (R j).h - b) :=
        Filter.Eventually.and (Ioo_mem_nhdsGT (sub_pos.2 i2))
          (Filter.Eventually.and (Ioo_mem_nhdsGT (sub_pos.2 i4))
            (Filter.Eventually.and (Ioo_mem_nhdsGT (sub_pos.2 j2)) (Ioo_mem_nhdsGT (sub_pos.2 j4))))
      exact hh.exists
    have m1 : (a + δ, b + δ) ∈ Ioo (R i).x ((R i).x + (R i).w) ×ˢ Ioo (R i).y ((R i).y + (R i).h) :=
      ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h1.1], by linarith [h2.2]⟩⟩
    have m2 : (a + δ, b + δ) ∈ Ioo (R j).x ((R j).x + (R j).w) ×ˢ Ioo (R j).y ((R j).y + (R j).h) :=
      ⟨⟨by linarith [h1.1], by linarith [h3.2]⟩, ⟨by linarith [h1.1], by linarith [h4.2]⟩⟩
    exact Set.disjoint_left.1 hd m1 m2

/-- the areas add up to at least the area of the square -/
theorem area_sum {n : ℕ} {R : Fin 7 → Rect} (h : IsMondrian n R) :
    n * n ≤ ∑ i, (R i).area := by
  open MeasureTheory in
  have hv : ∀ (a b c d : ℝ), 0 ≤ b → 
      volume (Icc a (a + b) ×ˢ Icc c (c + d)) = ENNReal.ofReal (b * d) := by
    intro a b c d hb
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      add_sub_cancel_left, add_sub_cancel_left, ← ENNReal.ofReal_mul hb]
  have h1 : MeasureTheory.volume (Icc (0 : ℝ) n ×ˢ Icc (0 : ℝ) n) ≤
      ∑ i, MeasureTheory.volume (R i).region := by
    rw [← h.cover]; exact MeasureTheory.measure_iUnion_fintype_le _ _
  have h2 := hv 0 n 0 n (Nat.cast_nonneg _)
  rw [zero_add] at h2
  rw [h2] at h1
  have h3 : ∀ i, MeasureTheory.volume (R i).region = ENNReal.ofReal (((R i).area : ℕ) : ℝ) := by
    intro i
    rw [Rect.region, hv _ _ _ _ (Nat.cast_nonneg _), Rect.area, Nat.cast_mul]
  simp only [h3] at h1
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ => Nat.cast_nonneg _)] at h1
  exact_mod_cast h1

theorem lower {n : ℕ} (hn : 10 ^ 6 ≤ n) {R : Fin 7 → Rect} (h : IsMondrian n R) :
    280 ≤ defect R := by
  by_contra hc
  have hT := til_of_mondrian (by omega) h
  have near : ∀ i j, (R i).area ≤ (R j).area + 279 := by
    intro i j
    have h1 : (R i).area ≤ ⨆ i, (R i).area :=
      le_ciSup (f := fun i => (R i).area) (Set.finite_range _).bddAbove i
    have h2 : (⨅ i, (R i).area) ≤ (R j).area :=
      ciInf_le (f := fun i => (R i).area) (OrderBot.bddBelow _) j
    unfold defect at hc
    omega
  have hs := area_sum h
  have hlow : ∀ i, n * n ≤ 7 * (R i).area + 7 * 279 := by
    intro i
    have : ∑ j, (R j).area ≤ ∑ _j : Fin 7, ((R i).area + 279) :=
      Finset.sum_le_sum fun j _ => near j i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega
  have hle : ∀ i, (R i).w ≤ n ∧ (R i).h ≤ n := by
    intro i
    obtain ⟨s1, s2, s3, s4⟩ := hT.sub i
    constructor
    · have : ((R i).w : ℝ) ≤ n := by linarith
      exact_mod_cast this
    · have : ((R i).h : ℝ) ≤ n := by linarith
      exact_mod_cast this
  have hN : Nice R := by
    refine ⟨fun i => ?_, near, h.noncongruent⟩
    have h1 := hlow i
    obtain ⟨h2, h3⟩ := hle i
    simp only [Rect.area] at h1
    constructor
    · by_contra h4
      have h5 : (R i).w * (R i).h ≤ 1000 * n := Nat.mul_le_mul (by omega) h3
      nlinarith
    · by_contra h4
      have h5 : (R i).w * (R i).h ≤ n * 1000 := Nat.mul_le_mul h2 (by omega)
      nlinarith
  exact no_tiling hT (fun ρ P => leaf_false hn hT hN ρ P)

/-! ### The construction of O'Kuhn and Slaughter -/

/-- the seven rectangles, with `p = q + 2 v`, `7 q - p = 2 u` -/
noncomputable def con (q u v : ℕ) : Fin 7 → Rect :=
  ![⟨14 * u, 0, 7 * (9 * q + 2 * v), 5 * (q + 2 * u)⟩,
    ⟨0, 0, 14 * u, 15 * (4 * q + v)⟩,
    ⟨0, 15 * (4 * q + v), 56 * q + 14 * v, 15 * u⟩,
    ⟨56 * q + 14 * v, 5 * (6 * q + 2 * u), 7 * (q + 2 * u), 5 * (9 * q + 2 * v)⟩,
    ⟨42 * q, 5 * (q + 2 * u), 63 * q, 25 * q⟩,
    ⟨14 * u, 5 * (q + 2 * u), 14 * v, 25 * (q + v)⟩,
    ⟨42 * q, 5 * (6 * q + 2 * u), 14 * (q + v), 25 * v⟩]

theorem con_mondrian {q u v : ℕ} (hu : 0 < u) (hv : 0 < v) (h : u + v = 3 * q) :
    IsMondrian (105 * q) (con q u v) := by
  have hq : 0 < q := by omega
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h' : (u : ℝ) = 3 * q - v := by
    have : (u : ℝ) + v = 3 * q := by exact_mod_cast h
    linarith
  have hvq : (v : ℝ) < 3 * q := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [con] <;> omega
  · ext ⟨x, y⟩
    simp only [mem_iUnion, Rect.region, mem_prod, mem_Icc, Fin.exists_fin_succ, con]
    simp
    rw [h']
    constructor
    · rintro (h | h | h | h | h | h | h) <;> obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h <;>
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      by_cases c1 : y ≤ 15 * (4 * q + v)
      · by_cases c2 : x ≤ 14 * (3 * q - v)
        · right; left; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
        by_cases c3 : y ≤ 5 * (q + 2 * (3 * q - v))
        · left; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
        by_cases c4 : x ≤ 42 * q
        · right; right; right; right; right; left; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
        by_cases c5 : y ≤ 5 * (6 * q + 2 * (3 * q - v))
        · right; right; right; right; left; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
        by_cases c6 : x ≤ 56 * q + 14 * v
        · right; right; right; right; right; right; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
        · right; right; right; left; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
      · by_cases c6 : x ≤ 56 * q + 14 * v
        · right; right; left; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
        · right; right; right; left; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · intro i j hij
    rw [interior_region, interior_region, Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨⟨h1, h2⟩, h3, h4⟩ ⟨⟨k1, k2⟩, k3, k4⟩
    fin_cases i <;> fin_cases j <;> first
      | exact hij rfl
      | (simp [con] at h1 h2 h3 h4 k1 k2 k3 k4; rw [h'] at *; linarith)
  · intro i j hij hc
    have hu2 : u = 3 * q - v := by omega
    fin_cases i <;> fin_cases j <;> first
      | exact hij rfl
      | (simp [con, Rect.Congruent] at hc; omega)

theorem con_defect {q u v : ℕ} (h : u + v = 3 * q) (hE : 9 * q ^ 2 = 2 * v ^ 2 + 2 * q * v + 1) :
    defect (con q u v) ≤ 280 := by
  have h' : (u : ℤ) = 3 * q - v := by omega
  have hE' : 9 * (q : ℤ) ^ 2 = 2 * (v : ℤ) ^ 2 + 2 * q * v + 1 := by exact_mod_cast hE
  have key : ∀ i, 1575 * q ^ 2 ≤ (con q u v i).area + 175 ∧
      (con q u v i).area ≤ 1575 * q ^ 2 + 105 := by
    intro i
    zify
    fin_cases i <;> simp [con, Rect.area] <;> (try rw [h']) <;> constructor <;> nlinarith
  have h1 : (⨆ i, (con q u v i).area) ≤ 1575 * q ^ 2 + 105 := ciSup_le fun i => (key i).2
  have h2 : 1575 * q ^ 2 - 175 ≤ ⨅ i, (con q u v i).area :=
    le_ciInf fun i => by have := (key i).1; omega
  unfold defect
  omega

/-- infinitely many solutions of the Pell type equation, in the variables `q`, `v` -/
theorem pell (N : ℕ) : ∃ q v : ℕ, N ≤ q ∧ 0 < v ∧ v < 3 * q ∧
    9 * q ^ 2 = 2 * v ^ 2 + 2 * q * v + 1 := by
  induction N with
  | zero => exact ⟨3, 5, by norm_num⟩
  | succ N ih =>
    obtain ⟨q, v, h1, h2, h3, h4⟩ := ih
    -- `p = q + 2 v`, `(p, q) ↦ (170 p + 741 q, 39 p + 170 q)`
    refine ⟨209 * q + 78 * v, 351 * q + 131 * v, by omega, by omega, by omega, ?_⟩
    zify at h4 ⊢
    linear_combination h4

theorem solution : Statement := by
  unfold Statement
  apply le_antisymm
  · apply liminf_le_of_frequently_le'
    rw [frequently_atTop]
    intro N
    obtain ⟨q, v, h1, h2, h3, h4⟩ := pell N
    refine ⟨105 * q, by omega, ?_⟩
    have hs : (3 * q - v) + v = 3 * q := by omega
    refine (iInf₂_le (con q (3 * q - v) v) (con_mondrian (by omega) h2 hs)).trans ?_
    exact_mod_cast con_defect hs h4
  · apply le_liminf_of_le (by isBoundedDefault)
    filter_upwards [eventually_ge_atTop (10 ^ 6)] with n hn
    refine le_iInf₂ fun R hR => ?_
    exact_mod_cast lower hn hR

end Swarm
#print axioms Swarm.solution
