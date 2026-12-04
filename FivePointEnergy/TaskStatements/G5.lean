module

public import FivePointEnergy.Contracts.SevenGroups

/-! Statement interfaces for the four parts of Schwartz's energy estimate. -/

@[expose] public section

noncomputable section

open scoped BigOperators InnerProductSpace

namespace FivePointEnergy.TaskStatements.G5

open FivePointEnergy.Contracts

/-- Membership in one of the four inverse stereographic images, or the north pole. -/
def InComponent (B : Block) (i : Fin 5) (v : UnitSphere) : Prop :=
  Fin.lastCases (v = northPole) (fun j =>
    ∃ q : Plane, (∀ d, B.lower j d ≤ q d ∧ q d ≤ B.upper j d) ∧ inverseStereo q = v) i

def ConvexWeights (w : Corner → ℝ) : Prop :=
  (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1

def weightedCorner (B : Block) (i : Fin 5) (w : Corner → ℝ) : E3 :=
  ∑ a, w a • (B.sphereCorner i a : E3)

def HullWeights (B : Block) (i : Fin 5) (v : UnitSphere) (w : Corner → ℝ) : Prop :=
  ConvexWeights w ∧ ‖(v : E3) - weightedCorner B i w‖ ≤ B.delta i

/-- Lemmas 9.7–9.8, with an explicit finite convex combination. -/
def G5_1 : Prop :=
  ∀ (B : Block), B.admissible → ∀ (i : Fin 5) (v : UnitSphere),
    InComponent B i v → ∃ w : Corner → ℝ, HullWeights B i v w

/-- The signed linear term and the positive powers use the same weights. -/
def directedPotential (k : ℕ) (u : ℝ) : ℝ :=
  if k = 1 then -G 1 u else G k u

/-- Lemma 9.3, with the partner and exponent quantified after the weight choice. -/
def G5_2 : Prop :=
  ∀ (B : Block), B.admissible →
    ∀ (i : Fin 5) (v : UnitSphere), InComponent B i v →
    ∀ (w : Corner → ℝ), HullWeights B i v w →
    ∀ (j : Fin 5) (z : UnitSphere), i ≠ j → InComponent B j z →
    ∀ k : ℕ, 1 ≤ k →
      (∑ a, w a * directedPotential k (chordSq (B.sphereCorner i a) z)) -
        directedPotential k (chordSq v z) ≤ B.directedError k i j

/-- The pointwise version of Theorem 8.1 consumed by the energy leaf verifier. -/
def G5_3 : Prop := EnergyBlockLowerBound

/-- Component hull diameter and the full segment comparison in Lemma 9.9. -/
structure G5_4 : Prop where
  diameterSq_le :
    ∀ (B : Block), B.admissible →
      ∀ (i : Fin 5) (w₁ w₂ : Corner → ℝ), ConvexWeights w₁ → ConvexWeights w₂ →
        ‖weightedCorner B i w₁ - weightedCorner B i w₂‖ ^ 2 ≤ B.diameterSq i
  diameterSq_attained :
    ∀ (B : Block), B.admissible → ∀ i : Fin 5, ∃ a b : Corner,
      chordSq (B.sphereCorner i a) (B.sphereCorner i b) = B.diameterSq i
  dot_le :
    ∀ (B : Block), B.admissible →
      ∀ (i j : Fin 5) (v z : UnitSphere) (w₁ w₂ : Corner → ℝ),
        InComponent B i v → InComponent B j z →
        HullWeights B i v w₁ → HullWeights B j z w₂ →
        ∀ t u : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → u ∈ Set.Icc (0 : ℝ) 1 →
          ⟪weightedCorner B i w₁ + t • ((v : E3) - weightedCorner B i w₁),
            weightedCorner B j w₂ + u • ((z : E3) - weightedCorner B j w₂)⟫_ℝ ≤
            B.dotBound i j

end FivePointEnergy.TaskStatements.G5

