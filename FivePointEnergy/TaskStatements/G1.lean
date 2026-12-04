module

public import FivePointEnergy.Contracts.SevenGroups
public import FivePointEnergy.Prerequisites.TumanovInput
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Basic

/-! Statement interfaces for Schwartz v4 §§3.1, 4 and Tumanov v2 §§2–6. -/

@[expose] public section

noncomputable section

open scoped BigOperators InnerProductSpace
open Polynomial

namespace FivePointEnergy.TaskStatements.G1

open FivePointEnergy.Contracts

inductive Case where
  | low | middle | high
  deriving DecidableEq

def Case.interval : Case → Set ℝ
  | .low => Set.Ioc 0 6
  | .middle => Set.Icc 6 13
  | .high => Set.Icc 13 sPlus

/-- Basis in the variable t = 4 - r^2. -/
def Case.basis : Case → Fin 5 → Polynomial ℝ
  | .low => ![1, X, X ^ 2, X ^ 4, X ^ 6]
  | .middle => ![1, X, X ^ 2, X ^ 5, X ^ 10 + 28 * X ^ 5 + 102 * X ^ 2]
  | .high => ![1, X, X ^ 2, X ^ 5 - 25 * X, X ^ 10 + 13 * X ^ 5 + 68 * X ^ 2]

def Case.matrixScale : Case → ℤ
  | .low => 792
  | _ => 268536

def Case.inverseRows : Case → Fin 5 → Fin 5 → ℤ
  | .low => ![![0, 0, 792, 0, 0], ![792, 1152, -1944, -54, -288],
      ![-1254, -96, 1350, 87, 376], ![528, -312, -216, -39, -98],
      ![-66, 48, 18, 6, 10]]
  | .middle => ![![0, 0, 268536, 0, 0], ![88440, 503040, -591480, -4254, -65728],
      ![-77586, -249648, 327234, 2361, 65896], ![41808, -19440, -22368, -2430, -9076],
      ![-402, 264, 138, 33, 68]]
  | .high => ![![0, 0, 268536, 0, 0], ![982890, 116040, -1098930, -52629, -267128],
      ![-91254, -240672, 331926, 3483, 68208], ![35778, -15480, -20298, -1935, -8056],
      ![-402, 264, 138, 33, 68]]

def matchingValue (i : Fin 5) (P : Polynomial ℝ) : ℝ :=
  ![P.eval 2, P.eval 1, P.eval 0, 4 * P.derivative.eval 2, 6 * P.derivative.eval 1] i

def rhs (s : ℝ) : Fin 5 → ℝ :=
  ![(2 : ℝ) ^ (-s / 2), (3 : ℝ) ^ (-s / 2), (4 : ℝ) ^ (-s / 2),
    s * (2 : ℝ) ^ (-s / 2), s * (3 : ℝ) ^ (-s / 2)]

def coeff (c : Case) (s : ℝ) (i : Fin 5) : ℝ :=
  (∑ j : Fin 5, (c.inverseRows i j : ℝ) * rhs s j) / (c.matrixScale : ℝ)

def interpolant (c : Case) (s : ℝ) : Polynomial ℝ :=
  ∑ i : Fin 5, C (coeff c s i) * c.basis i

def psi (s : ℝ) (P : Polynomial ℝ) : Polynomial ℝ :=
  C s * P - 2 * (4 - X) * P.derivative

def Matching (sign s : ℝ) (P : Polynomial ℝ) : Prop :=
  ∀ i, matchingValue i P = sign * rhs s i

def FourRolleRoots (Q : Polynomial ℝ) : Prop :=
  Q.IsRoot 1 ∧ Q.IsRoot 2 ∧
    (∃ u ∈ Set.Ioo (0 : ℝ) 1, Q.IsRoot u) ∧
    (∃ v ∈ Set.Ioo (1 : ℝ) 2, Q.IsRoot v)

def FourSimpleRoots (Q : Polynomial ℝ) : Prop :=
  ∃ u ∈ Set.Ioo (0 : ℝ) 1, ∃ v ∈ Set.Ioo (1 : ℝ) 2,
    (∀ z ∈ Set.Icc (0 : ℝ) 4, Q.IsRoot z ↔ z = u ∨ z = 1 ∨ z = v ∨ z = 2) ∧
    (∀ z ∈ ({u, 1, v, 2} : Set ℝ), Q.derivative.eval z ≠ 0)

def PointwiseLower (s : ℝ) (P : Polynomial ℝ) : Prop :=
  ∀ r ∈ Set.Ioc (0 : ℝ) 2, P.eval (4 - r ^ 2) ≤ riesz s (r ^ 2)

/-- The five matching equations, typed against the actual interpolation bases. -/
structure G1_1 : Prop where
  inverse :
    ∀ (c : Case) (i j : Fin 5),
      (∑ k : Fin 5, matchingValue i (c.basis k) * (c.inverseRows k j : ℝ)) =
        if i = j then (c.matrixScale : ℝ) else 0
  matching : ∀ (c : Case) (s : ℝ), Matching 1 s (interpolant c s)
  sameCases : ∀ s, interpolant .middle s = interpolant .high s
  roots : ∀ (c : Case) (s : ℝ), FourRolleRoots (psi s (interpolant c s))

/-- Lemma 4.5 and the endpoint expressions in §4.7. -/
structure G1_2 : Prop where
  positive : ∀ (c : Case) (s : ℝ), s ∈ c.interval → ∀ i : Fin 4, 0 < coeff c s i.succ
  endpoints : ∀ s ∈ Case.low.interval,
    0 < (psi s (interpolant .low s)).eval 0 ∧ 0 < (psi s (interpolant .low s)).eval 4
  nearZero : SmallExponentPositivity

/-- Case 1 of Lemma 4.6 and the common sign-to-bound argument. -/
structure G1_3 : Prop where
  caseOne : ∀ s ∈ Case.low.interval,
    FourSimpleRoots (psi s (interpolant .low s)) ∧ PointwiseLower s (interpolant .low s)
  lowerOfRoots : ∀ (s : ℝ) (P : Polynomial ℝ),
    0 < s → Matching 1 s P → FourSimpleRoots (psi s P) → PointwiseLower s P

abbrev G1_4 : Prop := Interpolation

def TumanovMinimizer (X : Config 5) : Prop :=
  ∀ Y : Config 5, tumanovEnergy X ≤ tumanovEnergy Y

def AffineNoncoplanar (X : Config 5) : Prop :=
  ∀ n : E3, n ≠ 0 → ∀ h : ℝ, ∃ i : Fin 5, ⟪n, (X i : E3)⟫_ℝ ≠ h

def Stationary (X : Config 5) : Prop :=
  ∀ i : Fin 5,
    (∑ j : Fin 5, let b := ⟪(X i : E3), (X j : E3)⟫_ℝ
      (1 + b) • ((X j : E3) - b • (X i : E3))) = 0

def centroidCoordinate (X : Config 5) (k : Fin 3) : ℝ :=
  ∑ i : Fin 5, (X i : E3) k

def alpha (X : Config 5) (i : Fin 5) : ℝ :=
  ∑ j : Fin 5, let b := ⟪(X i : E3), (X j : E3)⟫_ℝ
    b + b ^ 2

structure DiagonalEquilibrium (X : Config 5) (lam : Fin 3 → ℝ) : Prop where
  positive : ∀ k, 0 < lam k
  columns : ∀ k l : Fin 3,
    (∑ i : Fin 5, (X i : E3) k * (X i : E3) l) = if k = l then lam k else 0
  balance : ∀ (i : Fin 5) (k : Fin 3),
    (alpha X i - lam k) * (X i : E3) k = centroidCoordinate X k

/-- Tumanov §§2–3. The minimization hypothesis quantifies over all labelled tuples. -/
def G1_5 : Prop :=
  ∀ X : Config 5, TumanovMinimizer X →
    Valid X ∧ AffineNoncoplanar X ∧ Stationary X ∧
    ∃ Y : Config 5, Congruent X Y ∧ Valid Y ∧ AffineNoncoplanar Y ∧ Stationary Y ∧
      ∃ lam : Fin 3 → ℝ, DiagonalEquilibrium Y lam

/-- Tumanov Proposition 4.3, specialized to the diagonal data appearing in the project. -/
def G1_6 : Prop :=
  ∀ (X : Config 5) (lam : Fin 3 → ℝ), Valid X → DiagonalEquilibrium X lam →
    (∀ k : Fin 3, centroidCoordinate X k ≠ 0) → False

/-- Cases 2–3 of §4.8, including the numerical input and its simple-root consequence. -/
def G1_7 : Prop :=
  ∀ s ∈ Set.Icc (6 : ℝ) 16, ∃ beta : Polynomial ℝ,
    psi s (interpolant .middle s) = (X - 1) * (X - 2) * beta ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 4, 0 < (beta.derivative.derivative - beta.derivative).eval t) ∧
    beta.derivative.eval 0 < 0 ∧ 0 < beta.derivative.eval 4 ∧
    FourSimpleRoots (psi s (interpolant .middle s))

/-- Three distinct equatorial points and a reflected pair, up to congruence. -/
def EquatorRepresentation (X : Config 5) : Prop :=
  ∃ Y : Config 5, Congruent X Y ∧ ∃ r ∈ Set.Ioo (-1 : ℝ) 1, ∃ z : Fin 3 → ℂ,
    Function.Injective z ∧ (∀ i, ‖z i‖ = 1) ∧
    (∀ i : Fin 3, (Y ⟨i.val, i.isLt.trans (by decide : 3 < 5)⟩ : E3) =
      SphericalGeometry.vec3 (z i).re (z i).im 0) ∧
    (Y 3 : E3) = SphericalGeometry.vec3 r 0 (Real.sqrt (1 - r ^ 2)) ∧
    (Y 4 : E3) = SphericalGeometry.vec3 r 0 (-Real.sqrt (1 - r ^ 2))

/-- Tumanov Proposition 5.1. The stationary input also justifies the latitude variation. -/
def G1_8 : Prop :=
  ∀ (X : Config 5) (lam : Fin 3 → ℝ), Valid X → AffineNoncoplanar X → Stationary X →
    DiagonalEquilibrium X lam → (∃ k : Fin 3, centroidCoordinate X k = 0) →
    EquatorRepresentation X

def eliminationB (r : ℝ) (x : ℂ) : ℂ := 3 * x ^ 2 + 2 * (r : ℂ) ^ 2

def eliminationD (r : ℝ) (x y : ℂ) : ℂ :=
  x * y ^ 2 + 2 * (r : ℂ) ^ 2 * x + 4 * y + 4 * (r : ℂ)

def eliminationF (r : ℝ) (x y : ℂ) : ℂ :=
  eliminationB r x * eliminationB r y - eliminationD r x y * eliminationD r y x

def eliminationH (r : ℝ) (x y : ℂ) : ℂ :=
  eliminationB r x * ((r : ℂ) * y ^ 2 + 2 * y + 8 * (r : ℂ) ^ 3 + 3 * (r : ℂ)) -
    2 * (r : ℂ) * x * eliminationD r x y

/-- Tumanov §6, using the three polynomial consequences of (25) and (27). -/
def G1_9 : Prop :=
  ∀ (r : ℝ) (x y : ℂ), r ≠ 0 →
    eliminationF r x y = 0 → eliminationH r x y = 0 → eliminationH r y x = 0 → x = y

abbrev G1_10 : Prop := TumanovMinimum

def negativeRows : Fin 5 → Fin 5 → ℤ :=
  ![![0, 0, -144, 0, 0], ![-312, -96, 408, 24, 80], ![684, -288, -396, -54, -144],
    ![-402, 264, 138, 33, 68], ![30, -24, -6, -3, -4]]

def negativeCoeff (s : ℝ) (i : Fin 5) : ℝ :=
  (∑ j : Fin 5, (negativeRows i j : ℝ) * rhs s j) / 144

def negativeInterpolant (s : ℝ) : Polynomial ℝ :=
  ∑ i : Fin 5, C (negativeCoeff s i) * (![1, X, X ^ 2, X ^ 3, X ^ 5] i)

/-- Schwartz v4 Theorem 3.14 and the reconstructed 2016 v3 Case 4. -/
structure G1_N : Prop where
  certificate : ∀ s ∈ Set.Ioo (-2 : ℝ) 0,
    Matching (-1) s (negativeInterpolant s) ∧
    (∀ i : Fin 4, 0 < negativeCoeff s i.succ) ∧
    0 < (psi s (negativeInterpolant s)).eval 0 ∧ (negativeInterpolant s).eval 4 < 0 ∧
    FourSimpleRoots (psi s (negativeInterpolant s)) ∧ PointwiseLower s (negativeInterpolant s)
  compare : ∀ s ∈ Set.Ioo (-2 : ℝ) 0, ∀ X : Config 5, Valid X →
    energy (G 3) tbp < energy (G 3) X →
    energy (G 5) tbp < energy (G 5) X →
    energy (riesz s) tbp < energy (riesz s) X

end FivePointEnergy.TaskStatements.G1

