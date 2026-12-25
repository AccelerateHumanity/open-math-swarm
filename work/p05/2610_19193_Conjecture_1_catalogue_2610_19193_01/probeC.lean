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
            simp only [cond_false, Bool.and_eq_true] at h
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
            simp only [cond_false, Bool.and_eq_true] at h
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
          simp only [hH']; rw [if_pos ⟨by linarith, ht'⟩]
        have hl : ∀ t, t < a → H' t = H t := by
          intro t ht
          simp only [hH']; rw [if_neg]; rintro ⟨h, _⟩; linarith
        have hr : ∀ t, (R i).x + (R i).w ≤ t → H' t = H t := by
          intro t ht
          simp only [hH']; rw [if_neg]; rintro ⟨_, h⟩; linarith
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
              · simp only [hH']; rw [if_neg h8]; exact h7
          · intro h7
            by_cases h8 : (R i).x ≤ u ∧ u < (R i).x + (R i).w
            · rw [hin u (by linarith [h8.1]) h8.2] at h7
              rcases lt_or_ge v c with h9 | h9
              · rw [hI.cur u (by linarith [h8.1]) (by linarith [h8.2])] at hh
                obtain ⟨j, hj, hj'⟩ := hh.2 h9
                exact ⟨j, Finset.mem_insert_of_mem hj, hj'⟩
              · exact ⟨i, Finset.mem_insert_self _ _, h8.1, h8.2, by linarith, h7⟩
            · simp only [hH'] at h7; rw [if_neg h8] at h7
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

#print axioms no_tiling
end Swarm
