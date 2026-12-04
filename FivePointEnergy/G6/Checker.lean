module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace FivePointEnergy.G6

structure Rect where
  xlo : ℚ
  xhi : ℚ
  ylo : ℚ
  yhi : ℚ
  deriving Repr

abbrev Block := Fin 4 → Rect

def rect (scale : ℕ) (a b c d : ℤ) : Rect :=
  ⟨(a : ℚ) / scale, (b : ℚ) / scale, (c : ℚ) / scale, (d : ℚ) / scale⟩

def initial : Block :=
  ![rect 1 0 2 0 0, rect 1 (-2) 2 (-2) 2,
    rect 1 (-2) 2 (-2) 2, rect 1 (-2) 2 (-2) 2]

def upsilon : Block :=
  ![rect 512 433 498 0 0, rect 512 (-16) 16 (-464) (-349),
    rect 512 (-498) (-400) (-24) 24, rect 512 (-16) 16 349 464]

def replace (b : Block) (i : Fin 4) (r : Rect) : Block :=
  fun j => if j = i then r else b j

def xHalf (r : Rect) (upper : Bool) : Rect :=
  let m := (r.xlo + r.xhi) / 2
  if upper then {r with xlo := m} else {r with xhi := m}

def yHalf (r : Rect) (upper : Bool) : Rect :=
  let m := (r.ylo + r.yhi) / 2
  if upper then {r with ylo := m} else {r with yhi := m}

def xChild (b : Block) (upper : Bool) : Block := replace b 0 (xHalf (b 0) upper)

def xyChild (b : Block) (i : Fin 4) (right top : Bool) : Block :=
  replace b i (yHalf (xHalf (b i) right) top)

def subrect (r s : Rect) : Bool :=
  decide (s.xlo ≤ r.xlo ∧ r.xhi ≤ s.xhi ∧ s.ylo ≤ r.ylo ∧ r.yhi ≤ s.yhi)

def inUpsilon (b : Block) : Bool :=
  subrect (b 0) (upsilon 0) && subrect (b 1) (upsilon 1) &&
  subrect (b 2) (upsilon 2) && subrect (b 3) (upsilon 3)

inductive Potential where
  | g4
  | g10sharp

def terms : Potential → List (ℕ × ℚ)
  | .g4 => [(4, 1)]
  | .g10sharp => [(10, 1), (5, 13), (2, 68)]

def target : Potential → ℚ
  | .g4 => 99
  | .g10sharp => 10518

def cushion : ℚ := 1 / 2^50

abbrev Vec := ℚ × ℚ × ℚ

def stereo (p : ℚ × ℚ) : Vec :=
  let d := 1 + p.1^2 + p.2^2
  (2*p.1/d, 2*p.2/d, 1 - 2/d)

def north : Vec := (0, 0, 1)

def chordSq (v w : Vec) : ℚ :=
  (v.1 - w.1)^2 + (v.2.1 - w.2.1)^2 + (v.2.2 - w.2.2)^2

def pairBase (v w : Vec) : ℚ := 4 - chordSq v w

def segment (r : Rect) : List Vec :=
  [stereo (r.xlo, r.ylo), stereo (r.xhi, r.yhi)]

def corners (r : Rect) : Vec × Vec × Vec × Vec :=
  (stereo (r.xlo, r.ylo), stereo (r.xhi, r.ylo),
    stereo (r.xhi, r.yhi), stereo (r.xlo, r.yhi))

def square (r : Rect) : List Vec :=
  let (a, b, c, d) := corners r
  [a,b,c,d]

def measSegment (r : Rect) : ℚ × ℚ :=
  let d := chordSq (stereo (r.xlo, r.ylo)) (stereo (r.xhi, r.yhi))
  (d, d/8+d^2/32)

def measSquare (r : Rect) : ℚ × ℚ :=
  let (a, b, c, d) := corners r
  let ab := chordSq a b
  let bc := chordSq b c
  let cd := chordSq c d
  let da := chordSq d a
  let chi := fun x : ℚ => (x+x^2)/4
  (max (max ab bc) (max (max cd da) (max (chordSq a c) (chordSq b d))),
    max (chi ab) (chi cd) + max (chi bc) (chi da))

def points (b : Block) : Fin 5 → List Vec :=
  ![segment (b 0), square (b 1), square (b 2), square (b 3), [north]]

def measures (b : Block) : Fin 5 → ℚ × ℚ :=
  ![measSegment (b 0), measSquare (b 1), measSquare (b 2), measSquare (b 3), (0, 0)]

def pairs : List (Fin 5 × Fin 5) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

def localError (p : Potential) (b : Block) (i j : Fin 5) : ℚ :=
  let (diameter, δ) := measures b i
  let δ' := (measures b j).2
  let high := ((points b i).flatMap fun x => (points b j).map (pairBase x)).foldl max 0
  let u := if j = 4 then high else high + 2*(δ+δ'+δ*δ')
  ((terms p).map fun (k, c) =>
    c * ((k*(k-1) : ℕ)/2 * u^(k-2) * diameter + (2*k : ℕ)*u^(k-1)*δ)).sum

def totalError (p : Potential) (b : Block) : ℚ :=
  (pairs.map fun (i, j) => localError p b i j + if j = 4 then 0 else localError p b j i).sum

def roundDown (q : ℚ) : ℤ := (q * (2^64 : ℕ)).floor

def roundUp (q : ℚ) : ℤ := -roundDown (-q)

def pairEnergy (p : Potential) (v w : Vec) : ℚ :=
  ((terms p).map fun (k, c) => c*(pairBase v w)^k).sum

def getVertex (b : Block) (choices : Fin 5 → ℕ) (i : Fin 5) : Vec :=
  ((points b i)[choices i]?).getD north

def pairTables (p : Potential) (b : Block) : List (Fin 5 × Fin 5 × Array (Array ℤ)) :=
  pairs.map fun (i, j) =>
    (i, j, ((points b i).map fun v =>
      ((points b j).map fun w => roundDown (pairEnergy p v w)).toArray).toArray)

def vertexChoices : List (Fin 5 → ℕ) :=
  [0,1].flatMap fun a =>
    [0,1,2,3].flatMap fun b =>
      [0,1,2,3].flatMap fun c =>
        [0,1,2,3].map fun d => ![a,b,c,d,0]

def vertexLower (tables : List (Fin 5 × Fin 5 × Array (Array ℤ)))
    (choices : Fin 5 → ℕ) : ℤ :=
  (tables.map fun (i,j,t) => ((t[choices i]?).getD #[])[choices j]?.getD 0).sum

def leafCheck (p : Potential) (b : Block) : Bool :=
  let tables := pairTables p b
  let threshold := roundUp (target p + cushion + totalError p b)
  vertexChoices.all fun choices => decide (threshold ≤ vertexLower tables choices)

inductive Certificate where
  | energy
  | special
  | bisect (left right : Certificate)
  | quarter (component : Fin 4) (sw se ne nw : Certificate)

def check (p : Potential) (b : Block) : Certificate → Bool
  | .energy => leafCheck p b
  | .special => match p with
    | .g4 => false
    | .g10sharp => inUpsilon b
  | .bisect l r => check p (xChild b false) l && check p (xChild b true) r
  | .quarter i sw se ne nw =>
    check p (xyChild b i false false) sw && check p (xyChild b i true false) se &&
    check p (xyChild b i true true) ne && check p (xyChild b i false true) nw

def root4 : Block :=
  ![rect 8 10 12 0 0, rect 8 1 2 (-6) (-5), rect 8 (-6) (-5) 1 2, rect 8 1 2 6 7]

def tree4 : Certificate :=
  .quarter 3 (.quarter 2 .energy .energy .energy .energy) .energy .energy .energy

def root10 : Block :=
  ![rect 64 60 62 0 0, rect 64 0 2 (-52) (-50), rect 64 (-60) (-58) 2 4, rect 64 0 1 51 52]

def tree10 : Certificate :=
  .quarter 2 .special .special (.quarter 1 .energy .energy .energy .energy)
    (.quarter 1 .energy .energy .energy .energy)

end FivePointEnergy.G6



