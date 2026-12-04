module

public import FivePointEnergy.Contracts.SevenGroups
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-! Statement interfaces for Schwartz v4 §5, in the seven free avatar coordinates. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FivePointEnergy.TaskStatements.G2

open FivePointEnergy.Contracts

/-- The four potentials normalized as in §5.2. -/
inductive LocalPotential where
  | g4 | g5Flat | g6 | scaledG10Sharp

def LocalPotential.potential : LocalPotential → ℝ → ℝ
  | .g4 => G 4
  | .g5Flat => Auxiliary.g5Flat.potential
  | .g6 => G 6
  | .scaledG10Sharp => fun u => Auxiliary.g10Sharp.potential u / 32

def localEnergy (a : LocalPotential) (q : Coordinates) : ℝ :=
  avatarEnergy a.potential (fromCoordinates q)

abbrev Coord (n : ℕ) := EuclideanSpace ℝ (Fin n)

def coordDirection {n : ℕ} (i : Fin n) : Coord n := WithLp.toLp 2 (Pi.single i 1)

/-- Mixed coordinate derivatives, with repetitions indexed by the slots of I. -/
def mixedPartial {n m : ℕ} (I : Fin m → Fin n) (F : Coord n → ℝ) (q : Coord n) : ℝ :=
  iteratedFDeriv ℝ m F q (fun j => coordDirection (I j))

def northBase (a b : ℝ) : ℝ := 4 * (a ^ 2 + b ^ 2) / (1 + a ^ 2 + b ^ 2)

def pairBase (a b c d : ℝ) : ℝ :=
  4 * (1 + 2 * a * c + 2 * b * d + (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2)) /
    ((1 + a ^ 2 + b ^ 2) * (1 + c ^ 2 + d ^ 2))

def rationalEnergy (a : LocalPotential) (q : Coordinates) : ℝ :=
  let p := fromCoordinates q
  (∑ i : Fin 4, a.potential (4 - northBase (p i 0) (p i 1))) +
    ∑ i : Fin 4, ∑ j : Fin 4, if i < j then
      a.potential (4 - pairBase (p i 0) (p i 1) (p j 0) (p j 1)) else 0

/-- Equations (62)–(63), smoothness, and a stationary centre. -/
structure G2_1 : Prop where
  formula : ∀ (a : LocalPotential) (q : Coordinates), localEnergy a q = rationalEnergy a q
  smooth : ∀ a : LocalPotential, ContDiff ℝ ⊤ (localEnergy a)
  stationary : ∀ (a : LocalPotential) (i : Fin 7), mixedPartial (fun _ : Fin 1 => i)
    (localEnergy a) tbpCenter = 0

def centerHessian (a : LocalPotential) (i j : Fin 7) : ℝ :=
  mixedPartial ![i, j] (localEnergy a) tbpCenter

/-- Lemma 5.4, with the exact entries in ℚ(√3) and a strict quadratic-form margin. -/
structure G2_2 : Prop where
  exactEntries : ∀ a : LocalPotential, ∃ A B : Fin 7 → Fin 7 → ℚ,
    ∀ i j, centerHessian a i j = (A i j : ℝ) + (B i j : ℝ) * Real.sqrt 3
  positiveMargin : ∀ (a : LocalPotential) (v : Coordinates), v ≠ 0 →
    39 * (∑ i : Fin 7, v i ^ 2) <
      ∑ i : Fin 7, ∑ j : Fin 7, v i * centerHessian a i j * v j

def taylorScale : ℝ := 7 * (2 : ℝ) ^ (-(17 : ℤ))

/-- Lemma 5.5 for every coordinate word of each required length. -/
structure G2_3 : Prop where
  third : ∀ (a : LocalPotential) (I : Fin 3 → Fin 7),
    |mixedPartial I (localEnergy a) tbpCenter| < 45893
  higher : ∀ (a : LocalPotential) (j : Fin 3) (I : Fin (j.val + 4) → Fin 7),
    taylorScale ^ (j.val + 1) * |mixedPartial I (localEnergy a) tbpCenter| /
      ((j.val + 1).factorial : ℝ) < 75

/-- A monomial numerator over powers of the two positive quadratic denominators. -/
structure DerivativeTerm where
  coeff : ℤ
  exp : Fin 4 → ℕ
  leftPower : ℕ
  rightPower : ℕ

def DerivativeTerm.eval (T : DerivativeTerm) (q : Coord 4) : ℝ :=
  (T.coeff : ℝ) * (∏ i : Fin 4, q i ^ (T.exp i)) /
    ((1 + q 0 ^ 2 + q 1 ^ 2) ^ T.leftPower * (1 + q 2 ^ 2 + q 3 ^ 2) ^ T.rightPower)

def DerivativeTerm.degreeOK (T : DerivativeTerm) : Prop :=
  T.exp 0 + T.exp 1 ≤ 2 * T.leftPower ∧ T.exp 2 + T.exp 3 ≤ 2 * T.rightPower

def DerivativeTerm.bound (T : DerivativeTerm) : ℝ :=
  |(T.coeff : ℝ)| / 2 ^ (min (T.exp 0) (T.exp 1) + min (T.exp 2) (T.exp 3))

/-- The quotient-rule step with the denominator exponents kept in separate buckets. -/
def DerivativeTerm.step (T : DerivativeTerm) (i : Fin 4) : List DerivativeTerm :=
  let u := if i.val < 2 then T.leftPower else T.rightPower
  [⟨T.coeff * (T.exp i : ℤ), Function.update T.exp i (T.exp i - 1),
      T.leftPower, T.rightPower⟩,
   ⟨-2 * (u : ℤ) * T.coeff, Function.update T.exp i (T.exp i + 1),
      T.leftPower + (if i.val < 2 then 1 else 0),
      T.rightPower + (if i.val < 2 then 0 else 1)⟩]

def evalTerms (terms : List DerivativeTerm) (q : Coord 4) : ℝ :=
  (terms.map (fun T => T.eval q)).sum

def deriveTerms (word : List (Fin 4)) (terms : List DerivativeTerm) : List DerivativeTerm :=
  word.foldl (fun terms i => terms.flatMap (fun T => T.step i)) terms

/-- The reusable analytic part of Lemma 5.6 and the §5.5 monomial estimate. -/
structure G2_4 : Prop where
  stepCorrect : ∀ (T : DerivativeTerm) (i : Fin 4) (q : Coord 4),
    deriv (fun h : ℝ => T.eval (q + h • coordDirection i)) 0 =
      ((T.step i).map (fun U => U.eval q)).sum
  stepDegree : ∀ (T : DerivativeTerm) (i : Fin 4), T.degreeOK →
    ∀ U ∈ T.step i, U.coeff = 0 ∨ U.degreeOK
  termBound : ∀ (T : DerivativeTerm) (q : Coord 4), T.degreeOK → |T.eval q| ≤ T.bound
  iteratedCorrect : ∀ (m : ℕ) (I : Fin m → Fin 4) (terms : List DerivativeTerm) (q : Coord 4),
    mixedPartial I (evalTerms terms) q = evalTerms (deriveTerms (List.ofFn I) terms) q

abbrev G2_5 : Prop := LocalAnalysis

def usedExponents : Finset ℕ := {1, 2, 3, 4, 5, 6, 10}

def pairPower (k : ℕ) (q : Coord 4) : ℝ := pairBase (q 0) (q 1) (q 2) (q 3) ^ k
def northPower (k : ℕ) (q : Coord 2) : ℝ := northBase (q 0) (q 1) ^ k

/-- Lemma 5.6 and (64)–(66), with a common upper bound for both kinds of point pair. -/
structure G2_6 : Prop where
  pairs : ∀ k ∈ usedExponents, ∃ M : ℝ, 0 ≤ M ∧
    (∀ (I : Fin 7 → Fin 4) (q : Coord 4), |mixedPartial I (pairPower k) q| ≤ M) ∧
    (∀ (I : Fin 7 → Fin 2) (q : Coord 2), |mixedPartial I (northPower k) q| ≤ M) ∧
    (if k = 10 then taylorScale ^ 4 * (4 * M) / 24 / 32 ≤ 37643
      else taylorScale ^ 4 * (4 * M) / 24 ≤ 1 / 2)
  energy : ∀ a : LocalPotential, ∃ M : ℝ, 0 ≤ M ∧ taylorScale ^ 4 * M / 24 < 37664 ∧
    ∀ (I : Fin 7 → Fin 7) (q : Coordinates), q ∈ localCube →
      |mixedPartial I (localEnergy a) q| ≤ M

/-- The strict cubic local comparison invoked in v4 §3.7. -/
def G2_N : Prop :=
  ∀ p ∈ omega0, p ≠ fromCoordinates tbpCenter →
    energy (G 3) tbp < avatarEnergy (G 3) p

end FivePointEnergy.TaskStatements.G2

