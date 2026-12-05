module

public import FivePointEnergy.Contracts.SevenGroups

/-! Statement interfaces for the symmetric comparisons in Schwartz §7. -/

@[expose] public section

noncomputable section

namespace FivePointEnergy.TaskStatements.G4

open FivePointEnergy.Contracts

/-- The inverse squared chords of the opposite, north-pole, and cross pairs. -/
def oppositeBase (x : ℝ) : ℝ := (1 + x ^ 2) ^ 2 / (16 * x ^ 2)

def poleBase (x : ℝ) : ℝ := (1 + x ^ 2) / 4

def crossBase (x y : ℝ) : ℝ := (1 + x ^ 2) * (1 + y ^ 2) / (4 * (x ^ 2 + y ^ 2))

def otherPairEnergy (s x y : ℝ) : ℝ :=
  2 * poleBase x ^ (s / 2) + 2 * poleBase y ^ (s / 2) + 4 * crossBase x y ^ (s / 2)

def theta (s x y : ℝ) : ℝ := axisEnergy s x y - energy (riesz s) tbp

/-- The geometric identities used by the three critical comparisons. -/
structure G4_1 : Prop where
  axis_valid :
    ∀ x ∈ broadInterval, ∀ y ∈ broadInterval, Valid (avatar (axisParameters x y))
  axis_formula :
    ∀ (x y s : ℝ), 0 < x → 0 < y → 0 < s →
      axisEnergy s x y =
        oppositeBase x ^ (s / 2) + oppositeBase y ^ (s / 2) + otherPairEnergy s x y
  diagonal_base :
    ∀ t ∈ broadInterval, crossBase t t = 2 * oppositeBase t
  diagonal_between :
    ∀ x ∈ criticalInterval, ∀ y ∈ criticalInterval,
      diagonalMap x y ∈ Set.Icc (min x y) (max x y)
  diagonal_fixed :
    ∀ t ∈ criticalInterval, diagonalMap t t = t

/-- Theorem 3.8. -/
def G4_2 : Prop := CriticalI

def thetaXX (s x y : ℝ) : ℝ := deriv (fun u => deriv (fun v => theta s v y) u) x

def thetaYY (s x y : ℝ) : ℝ := deriv (fun u => deriv (fun v => theta s x v) u) y

def thetaXY (s x y : ℝ) : ℝ := deriv (fun u => deriv (fun v => theta s v u) x) y

def thetaSS (s x y : ℝ) : ℝ := deriv (fun u => deriv (fun v => theta v x y) u) s

/-- The spatial part of Lemma 7.5 and the positivity in Lemma 7.7. -/
def G4_3 : Prop :=
  ∀ s ∈ Set.Icc (13 : ℝ) 16, ∀ x ∈ broadInterval, ∀ y ∈ broadInterval,
    0 < thetaXX s x y ∧ 0 < thetaYY s x y ∧ 0 < thetaXY s x y ∧
    |thetaXX s x y| ≤ 4 ∧ |thetaYY s x y| ≤ 4

/-- The first closed range in Theorem 3.9. -/
def lowComparison : Prop :=
  ∀ s ∈ Set.Icc (13 : ℝ) 15, ∀ x ∈ broadInterval, ∀ y ∈ broadInterval, 0 < theta s x y

/-- Lemma 7.6, stated as existence of a vertex below the value plus its remainder. -/
def vertexRemainder : Prop :=
  ∀ (s₀ s₁ x₀ y₀ side : ℝ),
    s₀ ∈ Set.Icc (13 : ℝ) 16 → s₁ ∈ Set.Icc (13 : ℝ) 16 → s₀ ≤ s₁ → 0 ≤ side →
    x₀ ∈ broadInterval → x₀ + side ∈ broadInterval →
    y₀ ∈ broadInterval → y₀ + side ∈ broadInterval →
    ∀ s ∈ Set.Icc s₀ s₁, ∀ x ∈ Set.Icc x₀ (x₀ + side), ∀ y ∈ Set.Icc y₀ (y₀ + side),
      ∃ sv ∈ ({s₀, s₁} : Set ℝ), ∃ xv ∈ ({x₀, x₀ + side} : Set ℝ),
        ∃ yv ∈ ({y₀, y₀ + side} : Set ℝ),
          theta sv xv yv - ((s₁ - s₀) ^ 2 / 512 + side ^ 2) ≤ theta s x y

def G4_4 : Prop := lowComparison ∧ vertexRemainder

/-- The closed diagonal derivative certificate in place of the bound in (105). -/
def G4_5 : Prop :=
  ∀ s ∈ Set.Icc (15 : ℝ) sPlus, ∀ t ∈ criticalInterval,
    deriv (fun u => difference u t) s < 0

/-- Theorem 3.10 with the continuous strictly decreasing minimum made explicit. -/
def G4_6 : Prop := CriticalIII

/-- Critical III assembled from diagonal strict convexity and the left-end comparison.
The derivative and right-end certificates are already closed. -/
def G4_6Conditional : Prop :=
  (∀ s ∈ Set.Icc 15 sPlus, StrictConvexOn ℝ criticalInterval (difference s)) →
  (∀ t ∈ criticalInterval, 0 < difference 15 t) →
  G4_6

/-- The five rational signs used in §7.1 before the extension to real exponents. -/
def G4_7 : Prop :=
  ∀ x ∈ criticalInterval, ∀ y ∈ criticalInterval,
    let z := diagonalMap x y
    2 * oppositeBase z ≤ oppositeBase x + oppositeBase y ∧
    crossBase x y ≤ crossBase z z ∧
    poleBase x < 1 / 2 ∧ poleBase y < 1 / 2 ∧ poleBase z < 1 / 2 ∧
    1 / 2 < crossBase x y ∧ 1 / 2 < crossBase z z ∧
    otherPairEnergy 2 x y ≤ otherPairEnergy 2 z z ∧
    otherPairEnergy 14 z z ≤ otherPairEnergy 14 x y ∧
    otherPairEnergy 16 z z ≤ otherPairEnergy 16 x y ∧
    (55 / 64 < x → 55 / 64 < y → x ≠ y →
      otherPairEnergy 2 x y < otherPairEnergy 2 z z ∧
      otherPairEnergy 14 z z < otherPairEnergy 14 x y ∧
      otherPairEnergy 16 z z < otherPairEnergy 16 x y)

/-- The exponent derivative part of Lemma 7.5. -/
def G4_8 : Prop :=
  ∀ s ∈ Set.Icc (13 : ℝ) 16, ∀ x ∈ broadInterval, ∀ y ∈ broadInterval,
    |thetaSS s x y| ≤ 1 / 64

/-- The second closed range in Theorem 3.9. -/
def highComparison : Prop :=
  ∀ s ∈ Set.Icc (15 : ℝ) sPlus, ∀ x ∈ broadInterval, ∀ y ∈ broadInterval,
    (x ∉ criticalInterval ∨ y ∉ criticalInterval) → 0 < theta s x y

/-- The second comparison is delivered with the combined theorem. -/
def G4_9 : Prop := highComparison ∧ CriticalII

/-- The fixed right-end witness in §7.3. -/
def G4_10 : Prop := (445 / 512 : ℝ) ∈ criticalInterval ∧ difference sPlus (445 / 512) < 0

end FivePointEnergy.TaskStatements.G4

