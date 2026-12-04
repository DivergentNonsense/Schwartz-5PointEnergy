module

public import FivePointEnergy.Contracts.Block
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

noncomputable section

open scoped InnerProductSpace BigOperators

namespace FivePointEnergy
namespace Contracts

inductive Auxiliary
  | g4 | g5Flat | g5 | g6 | g10Sharp | g10SharpSharp
  deriving DecidableEq

def Auxiliary.potential (a : Auxiliary) (u : ℝ) : ℝ :=
  match a with
  | .g4 => G 4 u
  | .g5Flat => G 5 u - 25 * G 1 u
  | .g5 => G 5 u
  | .g6 => G 6 u
  | .g10Sharp => G 10 u + 13 * G 5 u + 68 * G 2 u
  | .g10SharpSharp => G 10 u + 28 * G 5 u + 102 * G 2 u

def avatarEnergy (F : ℝ → ℝ) (p : Parameters) : ℝ := energy F (avatar p)

def Minimizes (F : ℝ → ℝ) (X : Config 5) : Prop :=
  Valid X ∧ ∀ Y : Config 5, Valid Y → energy F X ≤ energy F Y

-- G0, containment, existence, and the final statement.

/-- Containment Theorem 3.2 for all six auxiliary potentials. -/
def Containment : Prop :=
  ∀ (a : Auxiliary) (X : Config 5), Valid X →
    energy a.potential X ≤ energy a.potential tbp →
    ∃ p ∈ omega, Congruent X (avatar p)

def PositiveMinimizerExists : Prop :=
  ∀ s : ℝ, 0 < s → ∃ X, Minimizes (riesz s) X

def PhaseTransitionAt (sStar : ℝ) : Prop :=
  sStar ∈ Set.Ioo 15 sPlus ∧
  (∀ (s : ℝ) (X : Config 5), 0 < s → s < sStar →
    (Minimizes (riesz s) X ↔ Congruent X tbp)) ∧
  (∃ P : Config 5, Valid P ∧ isPyramid P ∧ ¬ Congruent P tbp ∧
    ∀ X : Config 5, Minimizes (riesz sStar) X ↔ Congruent X tbp ∨ Congruent X P) ∧
  (∀ s ∈ Set.Ioo sStar sPlus, ∃ P : Config 5, Valid P ∧ isPyramid P ∧
    ∀ X : Config 5, Minimizes (riesz s) X ↔ Congruent X P)

def PhaseTransition : Prop := ∃! s, PhaseTransitionAt s

def UpperEndpoint : Prop :=
  ∃ P : Config 5, Valid P ∧ isPyramid P ∧
    ∀ X : Config 5, Minimizes (riesz sPlus) X ↔ Congruent X P

-- G1, three interpolation cases and the Tumanov bridge.

def TumanovMinimum : Prop :=
  ∀ X : Config 5, energy (G 2) tbp ≤ energy (G 2) X ∧
    (energy (G 2) tbp = energy (G 2) X ↔ Congruent X tbp)

def Interpolates
    (a b : Auxiliary) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, ∀ X : Config 5, Valid X →
    energy a.potential tbp < energy a.potential X →
    energy b.potential tbp < energy b.potential X →
    energy (riesz s) tbp < energy (riesz s) X

def Interpolation : Prop :=
  Interpolates .g4 .g6 (Set.Ioc 0 6) ∧
  Interpolates .g5 .g10SharpSharp (Set.Icc 6 13) ∧
  Interpolates .g5Flat .g10Sharp (Set.Icc 13 sPlus)

/-- The six rows in v4 §§4.6–4.7, with the positive scaling factors absorbed. -/
def interpolationRows : Fin 6 → Fin 6 → ℤ :=
  ![![792, 1152, -1944, -54, -288, 0],
    ![-1254, -96, 1350, 87, 376, 0],
    ![528, -312, -216, -39, -98, 0],
    ![-66, 48, 18, 6, 10, 0],
    ![-88, -128, 216, 6, 32, 11],
    ![-2112, 1664, 459, 219, 288, 0]]

def interpolationBasis (s : ℝ) : Fin 6 → ℝ :=
  let a := Real.rpow 2 (-s / 2)
  let b := Real.rpow 3 (-s / 2)
  let c := Real.rpow 4 (-s / 2)
  ![a, b, c, s * a, s * b, s * c]

def SmallExponentPositivity : Prop :=
  ∀ s ∈ Set.Ioc 0 (1 / 4 : ℝ), ∀ i : Fin 6,
    0 < ∑ j : Fin 6, (interpolationRows i j : ℝ) * interpolationBasis s j

-- G2, strict comparison on the closed local cube.

def LocalStrict (a : Auxiliary) : Prop :=
  ∀ p ∈ omega0, p ≠ fromCoordinates tbpCenter →
    energy a.potential tbp < avatarEnergy a.potential p

def LocalAnalysis : Prop := ∀ a : Auxiliary, LocalStrict a

-- G3, the actual first symmetrization map.

def symmetrize (p : Parameters) : Parameters :=
  let v := p 0 - p 2
  let w := p 1 - p 3
  let perpendicular := w - (⟪v, w⟫_ℝ / ‖v‖ ^ 2) • v
  axisParameters (‖v‖ / 2) (‖perpendicular‖ / 2)

def Symmetrization : Prop :=
  ∀ p ∈ upsilon,
    Valid (avatar (symmetrize p)) ∧
    (∃ x ∈ broadInterval, ∃ y ∈ broadInterval, symmetrize p = axisParameters x y) ∧
    (p ∈ axisSymmetric → symmetrize p = p) ∧
    ∀ s : ℝ, 12 ≤ s →
      avatarEnergy (riesz s) (symmetrize p) ≤ avatarEnergy (riesz s) p ∧
      (avatarEnergy (riesz s) (symmetrize p) = avatarEnergy (riesz s) p ↔
        symmetrize p = p)

-- G4, the three critical statements and the first numerical claim.

def diagonalMap (x y : ℝ) : ℝ := (x + y + (x - y) ^ 2) / 2

def difference (s t : ℝ) : ℝ := diagonalEnergy s t - energy (riesz s) tbp

def CriticalI : Prop :=
  ∀ s ∈ Set.Icc (14 : ℝ) 16, ∀ x ∈ criticalInterval, ∀ y ∈ criticalInterval,
    diagonalMap x y ∈ criticalInterval ∧
    (x ≠ y → diagonalEnergy s (diagonalMap x y) < axisEnergy s x y)

def CriticalII : Prop :=
  ∀ x ∈ broadInterval, ∀ y ∈ broadInterval,
    (∀ s ∈ Set.Icc (13 : ℝ) 15, energy (riesz s) tbp < axisEnergy s x y) ∧
    (x ∉ criticalInterval ∨ y ∉ criticalInterval →
      ∀ s ∈ Set.Icc (15 : ℝ) sPlus, energy (riesz s) tbp < axisEnergy s x y)

def CriticalIII : Prop :=
  ∃ sStar ∈ Set.Ioo 15 sPlus, ∃ tMin : ℝ → ℝ,
    (∀ s ∈ Set.Icc 15 sPlus, tMin s ∈ criticalInterval ∧
      ∀ t ∈ criticalInterval, difference s (tMin s) ≤ difference s t ∧
        (difference s (tMin s) = difference s t ↔ t = tMin s)) ∧
    ContinuousOn (fun s => difference s (tMin s)) (Set.Icc 15 sPlus) ∧
    StrictAntiOn (fun s => difference s (tMin s)) (Set.Icc 15 sPlus) ∧
    difference sStar (tMin sStar) = 0 ∧
    (∀ s ∈ Set.Ico 15 sStar, ∀ t ∈ criticalInterval, 0 < difference s t) ∧
    (∀ s ∈ Set.Ioc sStar sPlus, difference s (tMin sStar) < 0)

/-- The corrected derivative certificate and the fixed right-end witness. -/
def EndgameNumericalCertificate : Prop :=
  (∀ s ∈ Set.Icc 15 sPlus, ∀ t ∈ criticalInterval,
    deriv (fun u => difference u t) s < 0) ∧
  difference sPlus (445 / 512) < 0

-- G5's output EnergyBlockLowerBound is defined with the vertex and error formulas in Block.

/-- The only energy inequality a certificate leaf must pass to invoke G5. -/
theorem strict_of_energyLeaf (lowerBound : EnergyBlockLowerBound)
    (B : Block) (m : ℕ) (c : ℕ → ℕ) (p : Parameters)
    (hB : B.admissible) (hp : B.contains p)
    (hmargin : energy (mixedPotential m c) tbp <
      B.minVertexEnergy (mixedPotential m c) - B.energyError m c) :
    energy (mixedPotential m c) tbp < avatarEnergy (mixedPotential m c) p :=
  hmargin.trans_le (lowerBound B m c p hB hp)

-- G6, pointwise outputs after certificate replay.

def CalculationDomain (a : Auxiliary) : Set Parameters :=
  match a with
  | .g4 | .g5Flat | .g6 => omega \ omega0
  | .g10Sharp => omega \ (omega0 ∪ upsilon)
  | .g10SharpSharp => upsilon
  | .g5 => ∅

def Calculation : Prop :=
  ∀ a : Auxiliary, ∀ p ∈ CalculationDomain a,
    energy a.potential tbp < avatarEnergy a.potential p

/-- Typed dependencies for assembly; proof values are supplied by their work packages. -/
structure PhaseInputs : Prop where
  containment : Containment
  existence : PositiveMinimizerExists
  tumanov : TumanovMinimum
  interpolation : Interpolation
  localAnalysis : LocalAnalysis
  symmetrization : Symmetrization
  criticalI : CriticalI
  criticalII : CriticalII
  criticalIII : CriticalIII
  calculation : Calculation

end Contracts
end FivePointEnergy
