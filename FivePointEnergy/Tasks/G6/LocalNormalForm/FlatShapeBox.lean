module

public import FivePointEnergy.Tasks.G6.LocalNormalForm.ShapeBox
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Rational tangent-cofactor test for the signed quintic near the triangular bipyramid. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.LocalNormalForm.FlatShape

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

def shapeCoefficients (b : Block) (φ η : ℚ) : ℚ × ℚ × ℚ :=
  let F := boxFrame b φ
  let r := ringLower b
  let k₁ := r^3 + 2*r^2 + 3*r + 4
  let c := crossLower b
  let k₂ := c^3 + 4*c^2 + 12*c + 32
  let Q := ringCentroidUpper b
  let Z := axialUpper b
  (-100 + 8*k₂*F,
   -20 + k₁ * (4*(1-η)*F-Q),
   8*k₂*(halfLengthSqBounds b).1 - 3*max 0 (k₁ * (4*(η⁻¹-1)*Z+Q) + 20))

def checkShapeBox (b : Block) (φ η : ℚ) : Bool :=
  let c := shapeCoefficients b φ η
  decide (0 < (b 0).xlo ∧ (b 1).yhi < 0 ∧ 0 < (b 3).ylo ∧
    0 < (halfLengthSqBounds b).1 ∧ 0 < referenceAxisGap b ∧
    0 < φ ∧ φ ≤ 1 ∧ 0 < η ∧ η ≤ 1 ∧ 0 ≤ ringLower b ∧ 0 ≤ crossLower b ∧
    0 < c.1 ∧ 0 < c.2.2 ∧ 12100 < c.1*c.2.1)

private theorem coeff_cast (b : Block) (φ η : ℚ) :
    let c := shapeCoefficients b φ η
    (c.1 : ℝ) = shapeA .g5Flat (crossLower b) (boxFrame b φ) ∧
    (c.2.1 : ℝ) = shapeC .g5Flat (ringLower b) (boxFrame b φ) (ringCentroidUpper b) η ∧
    (c.2.2 : ℝ) = shapeD .g5Flat (ringLower b) (crossLower b) (halfLengthSqBounds b).1
      (axialUpper b) (ringCentroidUpper b) η := by
  norm_num [shapeCoefficients, shapeA, shapeC, shapeD, potentialCofactor, tangentCofactor,
    PairTangent.slope, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_max,
    Rat.cast_inv]
  constructor
  · ring_nf; simp
  · constructor
    · ring_nf; simp
    · congr 2 <;> ring_nf

theorem checkShapeBox_sound {b : Block} {φ η : ℚ} (h : checkShapeBox b φ η = true) :
    StrictOnBlock .g5Flat b := by
  obtain ⟨h₀,h₁,h₃,hR,hgap,hφ,hφ₁,hη,hη₁,hr,hc,hA,hD,hAC⟩ := of_decide_eq_true h
  obtain ⟨hA', hC', hD'⟩ := coeff_cast b φ η
  have hlA : 0 < shapeA .g5Flat (crossLower b) (boxFrame b φ) :=
    hA' ▸ Rat.cast_pos.mpr hA
  have hlD : 0 < shapeD .g5Flat (ringLower b) (crossLower b) (halfLengthSqBounds b).1
      (axialUpper b) (ringCentroidUpper b) η := hD' ▸ Rat.cast_pos.mpr hD
  have hlAC : (2*PairTangent.slope .g5Flat 2)^2 <
      shapeA .g5Flat (crossLower b) (boxFrame b φ) *
        shapeC .g5Flat (ringLower b) (boxFrame b φ) (ringCentroidUpper b) η := by
    rw [← hA', ← hC']
    norm_num [PairTangent.slope]
    exact_mod_cast hAC
  exact strict_of_shape_coefficients h₀ h₁ h₃ hR hgap hφ hφ₁ hη hη₁ hr hc hlA hlD hlAC

end FivePointEnergy.Tasks.G6.LocalNormalForm.FlatShape
