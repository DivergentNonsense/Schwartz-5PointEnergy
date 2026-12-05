module

public import FivePointEnergy.Tasks.G6.LocalNormalForm.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The positive quadratic form and exact potential-dependent radii. -/

open scoped BigOperators InnerProductSpace

set_option Elab.async false

@[expose] public section

namespace FivePointEnergy.Tasks.G6.LocalNormalForm

open FivePointEnergy.TaskStatements.G6

/-- The ten pair energies, ordered by axis, ring, and cross pairs. -/
noncomputable def groupedEnergy (p : PotentialId) (a b x y z : E3) : ℝ :=
  pointEnergy p a b + (pointEnergy p x y + pointEnergy p x z + pointEnergy p y z) +
    (pointEnergy p a x + pointEnergy p b x + pointEnergy p a y + pointEnergy p b y +
      pointEnergy p a z + pointEnergy p b z)

/-- The centroid's axial component is controlled by its three axial projections. -/
theorem axialCentroid_sq_le {x y z e w : E3} (he : ‖e‖ = 1) (hwe : ⟪w, e⟫_ℝ = 0)
    {s : ℝ} (hs : x + y + z = w + s • e) : s ^ 2 ≤ 3 * dotSquareSum x y z e := by
  have hs' : s = ⟪x, e⟫_ℝ + ⟪y, e⟫_ℝ + ⟪z, e⟫_ℝ := by
    have h := congrArg (fun q : E3 => ⟪q, e⟫_ℝ) hs
    simp only [inner_add_left, real_inner_smul_left, hwe, real_inner_self_eq_norm_sq, he] at h
    linarith only [h]
  rw [hs']
  unfold dotSquareSum
  nlinarith only [sq_nonneg (⟪x, e⟫_ℝ - ⟪y, e⟫_ℝ), sq_nonneg (⟪x, e⟫_ℝ - ⟪z, e⟫_ℝ),
    sq_nonneg (⟪y, e⟫_ℝ - ⟪z, e⟫_ℝ)]

/-- The coefficient of the squared pole midpoint. -/
noncomputable def shapeA (p : PotentialId) (ℓ₂ F : ℝ) : ℝ :=
  4 * PairTangent.slope p 0 + 8 * potentialCofactor p 2 ℓ₂ * F

/-- The coefficient of the squared transverse ring centroid. -/
noncomputable def shapeC (p : PotentialId) (ℓ₁ F Q η : ℝ) : ℝ :=
  PairTangent.slope p 1 + potentialCofactor p 1 ℓ₁ * (4 * (1 - η) * F - Q)

/-- The coefficient of the sum of squared axial coordinates of the ring. -/
noncomputable def shapeD (p : PotentialId) (ℓ₁ ℓ₂ R Z Q η : ℝ) : ℝ :=
  8 * potentialCofactor p 2 ℓ₂ * R -
    3 * max 0 (potentialCofactor p 1 ℓ₁ * (4 * (η⁻¹ - 1) * Z + Q) - PairTangent.slope p 1)

/-- The geometric assumptions to estimate the energy using the three shape variables. -/
structure ShapeBounds {a b : E3} (s : PoleAxis a b) (x y z w : E3) (d : ℝ)
    (ℓ₁ ℓ₂ F R Z Q η : ℝ) : Prop where
  ringUnit : ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖z‖ = 1
  centroid : x + y + z = w + d • s.direction
  plane : ⟪w, s.direction⟫_ℝ = 0
  frame : ∀ v : E3, ⟪v, s.direction⟫_ℝ = 0 → F * ‖v‖ ^ 2 ≤ dotSquareSum x y z v
  halfLength : R ≤ s.halfLength ^ 2
  axial : dotSquareSum x y z s.direction ≤ Z
  centroidSq : ‖x + y + z‖ ^ 2 ≤ Q
  ringLo : 0 ≤ ℓ₁
  ringPairs : ℓ₁ ≤ base x y ∧ ℓ₁ ≤ base x z ∧ ℓ₁ ≤ base y z
  crossLo : 0 ≤ ℓ₂
  crossPairs : ∀ q ∈ [x, y, z], ℓ₂ ≤ base a q ∧ ℓ₂ ≤ base b q
  weightPos : 0 < η
  weightLeOne : η ≤ 1

private theorem cross_slope_nonneg (p : PotentialId) : 0 ≤ PairTangent.slope p 2 := by
  cases p <;> norm_num [PairTangent.slope]

private theorem zero_offset (p : PotentialId) : PairTangent.offset p 0 = 0 := by
  cases p <;> norm_num [PairTangent.offset]

private theorem potential_base_zero (p : PotentialId) : p.potential 4 = 0 := by
  cases p <;> norm_num [PotentialId.potential, Contracts.Auxiliary.potential, G]

/-- A lower bound in the midpoint, transverse centroid and axial displacement. -/
theorem groupedEnergy_lower (p : PotentialId) {a b x y z w : E3} {s : PoleAxis a b}
    {d ℓ₁ ℓ₂ F R Z Q η : ℝ} (h : ShapeBounds s x y z w d ℓ₁ ℓ₂ F R Z Q η) :
    energy p.potential tbp + shapeA p ℓ₂ F * ‖s.midpoint‖ ^ 2 -
      4 * PairTangent.slope p 2 * ‖s.midpoint‖ * ‖w‖ + shapeC p ℓ₁ F Q η * ‖w‖ ^ 2 +
      shapeD p ℓ₁ ℓ₂ R Z Q η * dotSquareSum x y z s.direction ≤ groupedEnergy p a b x y z := by
  let v := s.midpoint
  let e := s.direction
  let r := s.halfLength
  let k₁ := potentialCofactor p 1 ℓ₁
  let k₂ := potentialCofactor p 2 ℓ₂
  let J := dotSquareSum x y z e
  let L := k₁ * (4 * (η⁻¹ - 1) * Z + Q) - PairTangent.slope p 1
  have hv : ⟪v, e⟫_ℝ = 0 := s.midpoint_orthogonal
  have hJ : 0 ≤ J := by dsimp [J, dotSquareSum]; positivity
  have hk₁ : 0 ≤ k₁ := potentialCofactor_nonneg p (by norm_num) h.ringLo
  have hk₂ : 0 ≤ k₂ := potentialCofactor_nonneg p (by norm_num) h.crossLo
  have haxis := PairTangent.tangent p (b := 0) (u := base a b) (by norm_num)
    (show 0 ≤ base a b by rw [s.base_eq]; positivity)
  simp only [zero_offset, sub_zero] at haxis
  change PairTangent.slope p 0 * base a b ≤ pointEnergy p a b at haxis
  have haxis' : PairTangent.slope p 0 * (4 * ‖v‖ ^ 2) ≤ pointEnergy p a b := by
    simpa only [s.base_eq] using haxis
  have ringBound := ring_energy_lower p x y z h.ringUnit.1 h.ringUnit.2.1 h.ringUnit.2.2
    h.ringLo h.ringPairs.1 h.ringPairs.2.1 h.ringPairs.2.2
  have ringResidualBound := ring_residual_lower h.ringUnit.1 h.ringUnit.2.1 h.ringUnit.2.2
    s.direction_unit h.plane h.centroid h.weightPos h.weightLeOne (h.frame w h.plane) h.axial h.centroidSq
  have rin := mul_le_mul_of_nonneg_left ringResidualBound hk₁
  have hcentSq : ‖x + y + z‖ ^ 2 = ‖w‖ ^ 2 + d ^ 2 := by
    rw [h.centroid, norm_add_smul_sq_of_orthogonal h.plane s.direction_unit]
  rw [hcentSq] at ringBound
  have cross (q : E3) (hq : q ∈ [x, y, z]) :
      2 * p.potential 2 + 4 * PairTangent.slope p 2 * ⟪v, q⟫_ℝ +
        8 * k₂ * (⟪v, q⟫_ℝ ^ 2 + r ^ 2 * ⟪q, e⟫_ℝ ^ 2) ≤
        pointEnergy p a q + pointEnergy p b q := by
    have haq := congrArg (fun u => pointEnergy p u q) s.left_eq
    have hbq := congrArg (fun u => pointEnergy p u q) s.right_eq
    rw [haq, hbq, real_inner_comm e q]
    exact cross_pair_lower p v e q r h.crossLo
      ((h.crossPairs q hq).1.trans_eq (congrArg (base · q) s.left_eq))
      ((h.crossPairs q hq).2.trans_eq (congrArg (base · q) s.right_eq))
  have crossX := cross x (by simp)
  have crossY := cross y (by simp)
  have crossZ := cross z (by simp)
  have hdot : ⟪v, x⟫_ℝ + ⟪v, y⟫_ℝ + ⟪v, z⟫_ℝ = ⟪v, w⟫_ℝ := by
    rw [← inner_add_right, ← inner_add_right, h.centroid, inner_add_right, real_inner_smul_right, hv]
    ring
  have hdot' := congrArg ((4 * PairTangent.slope p 2) * ·) hdot
  have hdotLower := mul_le_mul_of_nonneg_left
    (show -(‖v‖ * ‖w‖) ≤ ⟪v, w⟫_ℝ from (abs_le.mp (abs_real_inner_le_norm _ _)).1)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (cross_slope_nonneg p))
  have hpFrame := mul_le_mul_of_nonneg_left (h.frame v hv) (show 0 ≤ 8 * k₂ by positivity)
  have hr := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (show R ≤ r ^ 2 from h.halfLength) hJ)
    (show 0 ≤ 8 * k₂ by positivity)
  have hz := axialCentroid_sq_le s.direction_unit h.plane h.centroid
  have hz' : L * d ^ 2 ≤ 3 * max 0 L * J := by
    calc
      L * d ^ 2 ≤ max 0 L * d ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
      _ ≤ max 0 L * (3 * J) := mul_le_mul_of_nonneg_left hz (le_max_left _ _)
      _ = _ := by ring
  rw [energy_tbp, potential_base_zero, add_zero]
  change (6 * p.potential 2 + 3 * p.potential 3 +
    (4 * PairTangent.slope p 0 + 8 * k₂ * F) * ‖v‖ ^ 2 -
    4 * PairTangent.slope p 2 * ‖v‖ * ‖w‖ +
    (PairTangent.slope p 1 + k₁ * (4 * (1 - η) * F - Q)) * ‖w‖ ^ 2 +
    (8 * k₂ * R - 3 * max 0 L) * J) ≤ groupedEnergy p a b x y z
  dsimp only [L, J, dotSquareSum] at hz' hpFrame hr
  unfold groupedEnergy
  dsimp only [J, dotSquareSum]
  rw [real_inner_comm v x, real_inner_comm v y, real_inner_comm v z] at hpFrame
  linear_combination haxis' + ringBound + rin + crossX + crossY + crossZ - hdot' +
    hdotLower + hpFrame + hr + hz'


/-- Strict comparison from positive shape coefficients and a positive determinant. -/
theorem groupedEnergy_gt (p : PotentialId) {a b x y z w : E3} {s : PoleAxis a b}
    {d ℓ₁ ℓ₂ F R Z Q η : ℝ} (h : ShapeBounds s x y z w d ℓ₁ ℓ₂ F R Z Q η)
    (hA : 0 < shapeA p ℓ₂ F) (hD : 0 < shapeD p ℓ₁ ℓ₂ R Z Q η)
    (hdet : (2 * PairTangent.slope p 2) ^ 2 < shapeA p ℓ₂ F * shapeC p ℓ₁ F Q η)
    (hne : ‖s.midpoint‖ ≠ 0 ∨ ‖w‖ ≠ 0 ∨ dotSquareSum x y z s.direction ≠ 0) :
    energy p.potential tbp < groupedEnergy p a b x y z := by
  have hp := shape_gap hA hD hdet
    (show 0 ≤ dotSquareSum x y z s.direction by unfold dotSquareSum; positivity) hne
  have hl := groupedEnergy_lower p h
  nlinarith only [hp, hl]

theorem base_eq_chord (a b : UnitSphere) : base (a : E3) (b : E3) = 4 - chordSq a b := by
  unfold base chordSq
  rw [dist_eq_norm]
  change _ = 4 - ‖(a : E3) - (b : E3)‖ ^ 2
  rw [norm_sub_sq_real, SphericalGeometry.sphere_norm, SphericalGeometry.sphere_norm]
  ring

theorem pointEnergy_eq (p : PotentialId) (a b : UnitSphere) :
    pointEnergy p (a : E3) (b : E3) = p.potential (chordSq a b) := by
  rw [pointEnergy, base_eq_chord, sub_sub_cancel]

/-- Reorder the ten pairs of the chart avatar into the axis, ring, and cross groups. -/
theorem energy_eq_groupedEnergy (p : PotentialId) (X : Config 5) :
    energy p.potential X = groupedEnergy p (X 0 : E3) (X 2 : E3) (X 1 : E3) (X 3 : E3) (X 4 : E3) := by
  unfold groupedEnergy energy
  norm_num [pointEnergy_eq, Fin.sum_univ_succ]
  rw [chordSq_comm (X 2) (X 1)]
  ring

/-- Common scalar estimates for a chart cube of radius at most `1/16`. -/
noncomputable def cubeFrame (h : ℝ) : ℝ :=
  (1 - 3 * h) * (3 / 2) * (1 - (7 * h / 5)^2) - ((3 * h)⁻¹ - 1) * (2 * (11 * h / 5)^2)

noncomputable def cubeLoRing (h : ℝ) : ℝ := 1 - 44 * h / 5
noncomputable def cubeLoCross (h : ℝ) : ℝ := 2 - 37 * h / 5
noncomputable def cubeHalfLengthSq (h : ℝ) : ℝ := 1 - (51 * h / 40)^2
noncomputable def cubeAxial (h : ℝ) : ℝ := 2 * (18 * h / 5)^2 + (7 * h / 5)^2
noncomputable def cubeCentroidSq (h : ℝ) : ℝ := (22 * h / 5)^2

/-- Radii with a rational positive margin for the three shape variables. -/
def analyticRadius : PotentialId → ℚ
  | .g3 => 1 / 20
  | .g4 => 1 / 20
  | .g5Flat => 1 / 40
  | .g6 => 1 / 48
  | .g10Sharp => 1 / 72
  | .g10SharpSharp => 1 / 72

theorem analyticRadius_pos (p : PotentialId) : (0 : ℝ) < (analyticRadius p : ℝ) := by
  cases p <;> norm_num [analyticRadius]

theorem analyticRadius_le (p : PotentialId) : (analyticRadius p : ℝ) ≤ 1 / 16 := by
  cases p <;> norm_num [analyticRadius]

/-- Exact rational verification of the midpoint and axial coefficients and the determinant. -/
theorem analyticRadius_coefficients (p : PotentialId) :
    let h : ℝ := analyticRadius p
    let A := shapeA p (cubeLoCross h) (cubeFrame h)
    let C := shapeC p (cubeLoRing h) (cubeFrame h) (cubeCentroidSq h) h
    let D := shapeD p (cubeLoRing h) (cubeLoCross h) (cubeHalfLengthSq h) (cubeAxial h) (cubeCentroidSq h) h
    0 < A ∧ 0 < D ∧ (2 * PairTangent.slope p 2)^2 < A * C := by
  cases p <;> norm_num [analyticRadius, cubeFrame, cubeLoCross, cubeLoRing, cubeHalfLengthSq,
    cubeAxial, cubeCentroidSq, shapeA, shapeC, shapeD, potentialCofactor, tangentCofactor,
    PairTangent.slope, max_def]

end FivePointEnergy.Tasks.G6.LocalNormalForm
