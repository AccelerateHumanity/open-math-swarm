import Mathlib
namespace Swarm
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
#print axioms run_ok
end Swarm
