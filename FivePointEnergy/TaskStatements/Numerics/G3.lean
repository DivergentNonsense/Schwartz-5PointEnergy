module

public import FivePointEnergy.TaskStatements.G3
public import FivePointEnergy.Shared.PositiveDominance
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Rat.Floor

/-! Numerical interfaces for B32 and B43 in Schwartz v4 §§6.5–6.6. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FivePointEnergy.TaskStatements.Numerics.G3

open FivePointEnergy.PositiveDominance (InUnitCube)
open FivePointEnergy.TaskStatements.G3
  (crossEnergy horizontalStep lerp512 verticalCoordinates verticalStep)

/-- The B32 representative uses labels 0, 3 and 2 for `q₀,q₁,q₂`. Label 1
does not enter either the representative energy or its horizontal displacement.
The coordinates of `t` are `a,b,c,d,e` in the order of Lemma 6.8. -/
def horizontalCoordinates (heightSign offsetSign : ℝ) (t : Fin 5 → ℝ) : Parameters :=
  let x := lerp512 416 498 (t 0)
  let height := lerp512 0 (16 * heightSign) (t 1)
  let y := lerp512 348 465 (t 2)
  let offset := lerp512 0 (32 * offsetSign) (t 3)
  let midpoint := lerp512 0 49 (t 4)
  ![plane (x + midpoint) height, plane 0 0, plane (-x + midpoint) height, plane offset y]

/-- One closed-box energy comparison in B32 at the base exponent `s = 2`. -/
def HorizontalComparison (heightSign offsetSign : ℝ) : Prop :=
  ∀ t : Fin 5 → ℝ, InUnitCube t →
    let p := horizontalCoordinates heightSign offsetSign t
    crossEnergy 2 (horizontalStep p) 3 0 2 ≤ crossEnergy 2 p 3 0 2

def PlusPlus : Prop := HorizontalComparison 1 1
def PlusMinus : Prop := HorizontalComparison 1 (-1)
def MinusPlus : Prop := HorizontalComparison (-1) 1
def MinusMinus : Prop := HorizontalComparison (-1) (-1)

/-- Integer polynomials in the B43 box coordinates `a,b,c,d`. -/
abbrev B43Polynomial := MvPolynomial (Fin 4) ℤ

open MvPolynomial (C X monomial)

/-- Numerator and denominator powers for the inverse squared chord between
`(x,h)/512` and `(0,v)/512` at exponent 12. A common factor
`(4 * 512^2)^6` is omitted from the denominator here. -/
def b43PairPowers (h v : B43Polynomial) : B43Polynomial × B43Polynomial :=
  let x := 416 + 82 * X 1
  let r := (512 : B43Polynomial) ^ 2
  ( ((r + x ^ 2 + h ^ 2) * (r + v ^ 2)) ^ 6
  , (x ^ 2 + (h - v) ^ 2) ^ 6 )

/-- The pairs `01` and `03` before the displacement, followed by either pair after it. -/
def b43PairData : (B43Polynomial × B43Polynomial) ×
    (B43Polynomial × B43Polynomial) × (B43Polynomial × B43Polynomial) :=
  let y := 348 + 117 * X 0
  let h := 16 * X 3
  let shift := -59 * X 2
  (b43PairPowers h (-y + shift), b43PairPowers h (y + shift), b43PairPowers 0 y)

/-- The numerator obtained by clearing the three pair denominators in the B43 difference. -/
def b43Numerator : B43Polynomial :=
  let (lower, upper, image) := b43PairData
  lower.1 * upper.2 * image.2 + upper.1 * lower.2 * image.2 -
    2 * image.1 * lower.2 * upper.2

/-- The common denominator for the B43 energy difference. -/
def b43Denominator : B43Polynomial :=
  let (lower, upper, image) := b43PairData
  (4 * (512 : B43Polynomial) ^ 2) ^ 6 * lower.2 * upper.2 * image.2

/-- The actual before-minus-after energy of the representative B43 chord pair. -/
def b43Difference (t : Fin 4 → ℝ) : ℝ :=
  let p := verticalCoordinates (-1) (t 0) (t 1) (t 2) (t 3)
  crossEnergy 12 p 0 1 3 - crossEnergy 12 (verticalStep p) 0 1 3

def evalB43 (t : Fin 4 → ℝ) (p : B43Polynomial) : ℝ :=
  MvPolynomial.eval₂ (Int.castRingHom ℝ) t p

/-- Includes zero to define the maximum also for the zero polynomial.
The numerator delivery proves positivity of the actual maximum. -/
def b43MaxCoefficient : ℤ :=
  (insert (0 : ℤ) b43Numerator.coeffs).max' (Finset.insert_nonempty _ _)

/-- The coefficient rounded down after scaling the actual numerator by
`10^10 / b43MaxCoefficient`. Rational floor includes negative coefficients. -/
def b43RoundedCoefficient (m : Fin 4 →₀ ℕ) : ℤ :=
  Rat.floor (((10 : ℚ) ^ 10 * (b43Numerator.coeff m : ℚ)) / (b43MaxCoefficient : ℚ))

/-- The monomials removed in Step 2 of Lemma 6.12. -/
def b43RemovedTerms : Finset (Fin 4 →₀ ℕ) :=
  b43Numerator.support.filter fun m => b43RoundedCoefficient m = -1

/-- The fixed lower polynomial Ψ of B43. Both derivative tasks use this definition. -/
def b43Psi : B43Polynomial :=
  let retained := b43Numerator.support \ b43RemovedTerms
  (∑ m ∈ retained, monomial m (b43RoundedCoefficient m)) -
    C (b43RemovedTerms.card : ℤ) * (X 2 ^ 2 + X 3 ^ 2 + X 2 * X 3)

/-- Differentiate with respect to `a` `order` times, then evaluate using `evalB43`. -/
def b43DerivativeA : ℕ → B43Polynomial
  | 0 => b43Psi
  | order + 1 => MvPolynomial.pderiv (0 : Fin 4) (b43DerivativeA order)

/-- The exact numerator identity and the certified coefficient-compression lower bound. -/
def NumeratorAndLowerBound : Prop :=
  0 < b43MaxCoefficient ∧
  (∀ m ∈ b43RemovedTerms, 2 ≤ m 2 + m 3) ∧
  (∀ t : Fin 4 → ℝ, InUnitCube t →
    0 < evalB43 t b43Denominator ∧
    b43Difference t * evalB43 t b43Denominator = evalB43 t b43Numerator ∧
    evalB43 t b43Psi ≤ ((10 : ℝ) ^ 10 / (b43MaxCoefficient : ℝ)) * evalB43 t b43Numerator)

/-- Orders 0, 1 and 2 of the `a`-derivative on the full closed face `a = 0`. -/
def BoundaryDerivatives : Prop :=
  ∀ (order : Fin 3) (t : Fin 3 → ℝ), InUnitCube t →
    0 ≤ evalB43 ![0, t 0, t 1, t 2] (b43DerivativeA (order : ℕ))

/-- Nonnegativity of the third `a`-derivative throughout the closed unit box. -/
def ThirdDerivative : Prop :=
  ∀ t : Fin 4 → ℝ, InUnitCube t → 0 ≤ evalB43 t (b43DerivativeA 3)

end FivePointEnergy.TaskStatements.Numerics.G3
