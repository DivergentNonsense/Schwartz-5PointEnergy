module

public import FivePointEnergy.Contracts.SevenGroups
public import FivePointEnergy.Geometry.ExtendedRegion
public import FivePointEnergy.Geometry.RegionFacts
public import FivePointEnergy.Geometry.TBP
public import FivePointEnergy.Prerequisites.FourPoint

/-! Task statements for the common geometry, containment, and proof assembly. -/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace FivePointEnergy.TaskStatements.G0

open FivePointEnergy.Contracts

/-- Remaining common four-point and congruence facts. The labels may coincide. -/
structure G0_1 : Prop where
  fourPointLower : ∀ (k : ℕ) (X : Config 4), 1 ≤ k →
    6 * ((4 : ℝ) / 3) ^ k ≤ energy (G k) X
  fourPointEquality : ∀ (k : ℕ) (X : Config 4), 2 ≤ k →
    (energy (G k) X = 6 * ((4 : ℝ) / 3) ^ k ↔
      ∀ i j : Fin 4, i ≠ j → ⟪(X i : E3), (X j : E3)⟫_ℝ = -1 / 3)
  pyramidNotTBP : ∀ t ∈ criticalInterval, ¬ Congruent (pyramid t) tbp

/-- The geometry after even-pole selection, rotation, reflection, and sorting,
before the energy comparison controls the two norm cutoffs. -/
def Normalized (p : Parameters) : Prop :=
  evenAvatar p ∧ (∀ j : Fin 3, ‖p j.succ‖ ≤ ‖p 0‖) ∧
    p 1 1 ≤ p 2 1 ∧ p 2 1 ≤ p 3 1 ∧ 0 ≤ p 2 1 ∧ 0 < p 0 0 ∧ p 0 1 = 0

/-- Lemma 2.1, the normalized representative, and Theorem 3.2. -/
structure G0_2 : Prop where
  normalize : ∀ X : Config 5, Valid X → ∃ p, Normalized p ∧ Congruent X (avatar p)
  containment : Containment

abbrev G0_3 : Prop := PositiveMinimizerExists

def GlobalStrict (F : ℝ → ℝ) : Prop :=
  ∀ X : Config 5, Valid X → ¬ Congruent X tbp → energy F tbp < energy F X

/-- The exact comparison required of the sharp potential away from its competition region. -/
def SharpOutsideStrict : Prop :=
  ∀ X : Config 5, Valid X → ¬ Congruent X tbp →
    (¬ ∃ p ∈ upsilon, Congruent X (avatar p)) →
    energy Auxiliary.g10Sharp.potential tbp < energy Auxiliary.g10Sharp.potential X

/-- Corollary 3.13 supplies the auxiliary comparisons used in the phase assembly. -/
structure AuxiliaryComparisons : Prop where
  g4 : GlobalStrict Auxiliary.g4.potential
  g5Flat : GlobalStrict Auxiliary.g5Flat.potential
  g5 : GlobalStrict Auxiliary.g5.potential
  g6 : GlobalStrict Auxiliary.g6.potential
  g10SharpOutside : SharpOutsideStrict
  g10SharpSharp : GlobalStrict Auxiliary.g10SharpSharp.potential

/-- Theorem 1.1, the closed right-endpoint corollary, and the reusable auxiliary results. -/
def G0_4 : Prop :=
  G0_1 → PhaseInputs → AuxiliaryComparisons ∧ PhaseTransition ∧ UpperEndpoint

/-- The cubic case of the containment argument in v4 §3.7. -/
def G0_N : Prop :=
  ∀ X : Config 5, Valid X → energy (G 3) X ≤ energy (G 3) tbp →
    ∃ p ∈ omegaStar, Congruent X (avatar p)

/-- Theorem 1.2 and the minimizing cases of Theorem 1.3. -/
structure G0_N_A : Prop where
  negative : ∀ s ∈ Set.Ioo (-2 : ℝ) 0, ∀ X : Config 5,
    Minimizes (riesz s) X ↔ Congruent X tbp
  auxiliary : ∀ k : ℕ, 2 ≤ k → k ≤ 6 → ∀ X : Config 5,
    Minimizes (G k) X ↔ Congruent X tbp

/-- The square-based pyramid whose four base points have height -1/k for k ≥ 7. -/
def latitudeCompetitor (k : ℕ) : Config 5 :=
  pyramid (Real.sqrt (((k : ℝ) - 1) / ((k : ℝ) + 1)))

/-- The non-minimizing cases of Theorem 1.3, with the blueprint's explicit competitor. -/
def G0_P : Prop :=
  ∀ k : ℕ, 7 ≤ k →
    Valid (latitudeCompetitor k) ∧
    isPyramid (latitudeCompetitor k) ∧
    energy (G k) (latitudeCompetitor k) < energy (G k) tbp

end FivePointEnergy.TaskStatements.G0

