module

public import FivePointEnergy.Tasks.G6.LocalNormalForm.ShapeIntervals
public import FivePointEnergy.Tasks.G6.LocalNormalForm.ReferenceIntervals
import all FivePointEnergy.Tasks.G6.LocalNormalForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A rational shape test near a triangular bipyramid. The two weights are
certificate witnesses for the frame and axial estimates. -/

open scoped InnerProductSpace

@[expose] public section

namespace FivePointEnergy.Tasks.G6.LocalNormalForm

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

def ringLower (b : Block) : ℚ :=
  min (pairBounds b 1 3).1 (min (pairBounds b 1 4).1 (pairBounds b 3 4).1)

def crossLower (b : Block) : ℚ :=
  min (min (pairBounds b 0 1).1 (min (pairBounds b 0 3).1 (pairBounds b 0 4).1))
    (min (pairBounds b 2 1).1 (min (pairBounds b 2 3).1 (pairBounds b 2 4).1))

def boxFrame (b : Block) (φ : ℚ) : ℚ :=
  (1-φ) * (3/2) * (1-referenceAxisError b (halfLengthSqBounds b).2) -
    (φ⁻¹ - 1) * referenceRingError b

def shapeCoefficients (b : Block) (φ η : ℚ) : ℚ × ℚ × ℚ :=
  let F := boxFrame b φ
  let r := ringLower b
  let k₁ := r^2 + 2*r + 3
  let c := crossLower b
  let k₂ := c^2 + 4*c + 12
  let Q := ringCentroidUpper b
  let Z := axialUpper b
  (8*k₂*F,
   4 + k₁ * (4*(1-η)*F-Q),
   8*k₂*(halfLengthSqBounds b).1 - 3*max 0 (k₁ * (4*(η⁻¹-1)*Z+Q) - 4))

def checkShapeBox (b : Block) (φ η : ℚ) : Bool :=
  let c := shapeCoefficients b φ η
  decide (0 < (b 0).xlo ∧ (b 1).yhi < 0 ∧ 0 < (b 3).ylo ∧
    0 < (halfLengthSqBounds b).1 ∧ 0 < referenceAxisGap b ∧
    0 < φ ∧ φ ≤ 1 ∧ 0 < η ∧ η ≤ 1 ∧ 0 ≤ ringLower b ∧ 0 ≤ crossLower b ∧
    0 < c.1 ∧ 0 < c.2.2 ∧ 4096 < c.1*c.2.1)

private theorem ringLower_sound {b : Block} {x : Configuration} (hx : Contains b x) :
    (ringLower b : ℝ) ≤ base (point x 1) (point x 3) ∧
    (ringLower b : ℝ) ≤ base (point x 1) (point x 4) ∧
    (ringLower b : ℝ) ≤ base (point x 3) (point x 4) := by
  simp only [ringLower, Rat.cast_min]
  exact ⟨(min_le_left _ _).trans (base_mem hx 1 3).1,
    ((min_le_right _ _).trans (min_le_left _ _)).trans (base_mem hx 1 4).1,
    ((min_le_right _ _).trans (min_le_right _ _)).trans (base_mem hx 3 4).1⟩

private theorem crossLower_sound {b : Block} {x : Configuration} (hx : Contains b x)
    (u : E3) (hu : u ∈ [point x 1, point x 3, point x 4]) :
    (crossLower b : ℝ) ≤ base (point x 0) u ∧
    (crossLower b : ℝ) ≤ base (point x 2) u := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  simp only [crossLower, Rat.cast_min]
  rcases hu with rfl | rfl | rfl
  · exact ⟨((min_le_left _ _).trans (min_le_left _ _)).trans (base_mem hx 0 1).1,
      ((min_le_right _ _).trans (min_le_left _ _)).trans (base_mem hx 2 1).1⟩
  · exact ⟨((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans
        (base_mem hx 0 3).1,
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans
        (base_mem hx 2 3).1⟩
  · exact ⟨((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans
        (base_mem hx 0 4).1,
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans
        (base_mem hx 2 4).1⟩

private theorem coeff_cast (b : Block) (φ η : ℚ) :
    let c := shapeCoefficients b φ η
    (c.1 : ℝ) = shapeA .g4 (crossLower b) (boxFrame b φ) ∧
    (c.2.1 : ℝ) = shapeC .g4 (ringLower b) (boxFrame b φ) (ringCentroidUpper b) η ∧
    (c.2.2 : ℝ) = shapeD .g4 (ringLower b) (crossLower b) (halfLengthSqBounds b).1
      (axialUpper b) (ringCentroidUpper b) η := by
  norm_num [shapeCoefficients, shapeA, shapeC, shapeD, potentialCofactor, tangentCofactor,
    PairTangent.slope, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_max,
    Rat.cast_inv]
  constructor
  · ring_nf; simp
  · constructor
    · ring_nf; simp
    · congr 2 <;> ring_nf

private theorem no_zero_shape {p : PotentialId} {b : Block} {x : Configuration} (hx : Contains b x)
    (hd : parametersOf x ∈ p.domain)
    (hs₀ : 0 < (b 0).xlo) (hs₁ : (b 1).yhi < 0) (hs₃ : 0 < (b 3).ylo)
    {s : PoleAxis (point x 0) (point x 2)} {w : E3} {d : ℝ}
    (hc : point x 1 + point x 3 + point x 4 = w + d • s.direction) :
    ‖s.midpoint‖ ≠ 0 ∨ ‖w‖ ≠ 0 ∨ dotSquareSum (point x 1) (point x 3) (point x 4) s.direction ≠ 0 := by
  have hdΩ := Task_G6_4.domain_subset_omegaStar p hd
  obtain ⟨_, _, _, _, _, _, _, hz⟩ := hdΩ
  have hpar := from_cubeCoordinates (show (x 0).2 = 0 from hz)
  have hsigns : 0 < cubeCoordinates x 0 ∧ cubeCoordinates x 2 < 0 ∧ 0 < cubeCoordinates x 6 :=
    ⟨(Rat.cast_pos.mpr hs₀).trans_le (hx 0).1,
      (hx 1).2.2.2.trans_lt (Rat.cast_lt_zero.mpr hs₁),
      (Rat.cast_pos.mpr hs₃).trans_le (hx 3).2.2.1⟩
  have hc₀ := @eq_center_of_zero_shape (cubeCoordinates x) hsigns
  rw [hpar] at hc₀
  by_contra! he
  have hp := hc₀ hc he.1 he.2.1 he.2.2
  exact outside_local_of_domain p hd ⟨tbpCenter, fun _ => by simp, by simpa only [hp] using hpar⟩

/-- Apply the common geometric part of the shape test to any of the six potentials. -/
theorem strict_of_shape_coefficients {p : PotentialId} {b : Block} {φ η : ℚ}
    (h₀ : 0 < (b 0).xlo) (h₁ : (b 1).yhi < 0) (h₃ : 0 < (b 3).ylo)
    (hR : 0 < (halfLengthSqBounds b).1) (hgap : 0 < referenceAxisGap b)
    (hφ : 0 < φ) (hφ₁ : φ ≤ 1) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hr : 0 ≤ ringLower b) (hc : 0 ≤ crossLower b)
    (hlA : 0 < shapeA p (crossLower b) (boxFrame b φ))
    (hlD : 0 < shapeD p (ringLower b) (crossLower b) (halfLengthSqBounds b).1
      (axialUpper b) (ringCentroidUpper b) η)
    (hlAC : (2*PairTangent.slope p 2)^2 < shapeA p (crossLower b) (boxFrame b φ) *
      shapeC p (ringLower b) (boxFrame b φ) (ringCentroidUpper b) η) : StrictOnBlock p b := by
  intro x hx hd
  have ha := point_unit x 0
  have hb := point_unit x 2
  have hne : point x 0 ≠ point x 2 := by
    intro h
    have hp := (base_mem hx 0 2).2
    have hb : base (point x 0) (point x 2) = 4 := by
      rw [← h, base, real_inner_self_eq_norm_sq, ha]
      norm_num
    rw [hb] at hp
    have hh : (0 : ℝ) < (halfLengthSqBounds b).1 := Rat.cast_pos.mpr hR
    simp only [halfLengthSqBounds, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat] at hh
    linarith only [hp, hh]
  let s := PoleAxis.ofUnit ha hb hne
  let v := point x 1 + point x 3 + point x 4
  let d := ⟪v, s.direction⟫_ℝ
  let w := v - d • s.direction
  have hcen := centroid_decomposition v s.direction s.direction_unit
  have hE := referenceAxisError_sound (s := s) hx hgap.le (halfLengthSq_mem hx s).2
  have hM := referenceRingError_sound hx
  have hnorth : point x 4 = (northPole : E3) := rfl
  have hframe (u : E3) (hu : ⟪u, s.direction⟫_ℝ = 0) :
      (boxFrame b φ : ℝ) * ‖u‖ ^ 2 ≤ dotSquareSum (point x 1) (point x 3) (point x 4) u := by
    rw [hnorth]
    have hzero : ‖(northPole : E3) - northPole‖ ^ 2 = 0 := by rw [sub_self, norm_zero, zero_pow (by decide)]
    have hm : ‖point x 1 - (tbp 1 : E3)‖ ^ 2 + ‖point x 3 - (tbp 3 : E3)‖ ^ 2 +
        ‖(northPole : E3) - northPole‖ ^ 2 ≤ (referenceRingError b : ℝ) := by
      rw [hzero, add_zero]
      exact hM
    have hu' : ⟪s.direction, u⟫_ℝ = 0 := by simpa only [real_inner_comm s.direction u] using hu
    have hf := ring_frame_of_perturbation tbp_reference.frame (η := (φ : ℝ))
      (Rat.cast_pos.mpr hφ) (by exact_mod_cast hφ₁) hE hm u hu'
    simpa only [boxFrame, Rat.cast_sub, Rat.cast_one, Rat.cast_mul, Rat.cast_div,
      Rat.cast_ofNat, Rat.cast_inv] using hf
  have hsh : ShapeBounds s (point x 1) (point x 3) (point x 4) w d
      (ringLower b) (crossLower b) (boxFrame b φ) (halfLengthSqBounds b).1 (axialUpper b)
      (ringCentroidUpper b) η :=
    ⟨⟨point_unit _ _,point_unit _ _,point_unit _ _⟩, hcen.1, hcen.2, hframe,
      (halfLengthSq_mem hx s).1, axial_le hx s hR, ringCentroid_le hx,
      Rat.cast_nonneg.mpr hr, ringLower_sound hx, Rat.cast_nonneg.mpr hc,
      crossLower_sound hx, Rat.cast_pos.mpr hη, by exact_mod_cast hη₁⟩
  have hlt := groupedEnergy_gt p hsh hlA hlD hlAC (no_zero_shape hx hd h₀ h₁ h₃ hcen.1)
  change energy p.potential tbp < energy p.potential (avatar (parametersOf x))
  rw [energy_eq_groupedEnergy p (avatar (parametersOf x))]
  exact hlt

theorem checkShapeBox_sound {b : Block} {φ η : ℚ} (h : checkShapeBox b φ η = true) :
    StrictOnBlock .g4 b := by
  obtain ⟨h₀,h₁,h₃,hR,hgap,hφ,hφ₁,hη,hη₁,hr,hc,hA,hD,hAC⟩ := of_decide_eq_true h
  obtain ⟨hA', hC', hD'⟩ := coeff_cast b φ η
  have hlA : 0 < shapeA .g4 (crossLower b) (boxFrame b φ) :=
    hA' ▸ Rat.cast_pos.mpr hA
  have hlD : 0 < shapeD .g4 (ringLower b) (crossLower b) (halfLengthSqBounds b).1
      (axialUpper b) (ringCentroidUpper b) η := hD' ▸ Rat.cast_pos.mpr hD
  have hlAC : (2*PairTangent.slope .g4 2)^2 <
      shapeA .g4 (crossLower b) (boxFrame b φ) *
        shapeC .g4 (ringLower b) (boxFrame b φ) (ringCentroidUpper b) η := by
    rw [← hA', ← hC']
    norm_num [PairTangent.slope]
    exact_mod_cast hAC
  exact strict_of_shape_coefficients h₀ h₁ h₃ hR hgap hφ hφ₁ hη hη₁ hr hc hlA hlD hlAC

end FivePointEnergy.Tasks.G6.LocalNormalForm
