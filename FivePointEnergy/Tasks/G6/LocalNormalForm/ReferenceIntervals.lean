module

public import FivePointEnergy.Tasks.G6.LocalNormalForm
public import FivePointEnergy.Tasks.G6.TightPairBounds
import all FivePointEnergy.Tasks.G6.LocalNormalForm.Reference
import all FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.PairInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bounds for the reference axis and ring errors of a G6 box. -/

open scoped InnerProductSpace

@[expose] public section

namespace FivePointEnergy.Tasks.G6.LocalNormalForm

open FivePointEnergy.G6
open FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.PairInterval

/-- Lower bound on the horizontal difference of the two antipodal points. -/
def referenceAxisGap (b : Block) : ℚ :=
  (TightPairBounds.stereo (b 0) 0).1 - (TightPairBounds.stereo (b 2) 0).2

/-- Upper bound on the squared distance from the pole direction to the reference axis. -/
def referenceAxisError (b : Block) (R : ℚ) : ℚ := 2 - 2 * referenceAxisGap b / (1 + R)

theorem referenceAxisError_sound {b : Block} {x : Configuration} {R : ℚ}
    {s : PoleAxis (avatar (parametersOf x) 0 : E3) (avatar (parametersOf x) 2 : E3)}
    (hx : Contains b x) (hgap : 0 ≤ referenceAxisGap b) (hR : s.halfLength ^ 2 ≤ (R : ℝ)) :
    ‖(tbp 0 : E3) - s.direction‖ ^ 2 ≤ (referenceAxisError b R : ℝ) := by
  let X := avatar (parametersOf x)
  have hl := (TightPairBounds.stereo_mem (hx 0) 0).1
  have hr := (TightPairBounds.stereo_mem (hx 2) 0).2
  change _ ≤ (X 0 : E3) 0 at hl
  change (X 2 : E3) 0 ≤ _ at hr
  have hδ : (referenceAxisGap b : ℝ) ≤ (X 0 : E3) 0 - (X 2 : E3) 0 := by
    simpa only [referenceAxisGap, Rat.cast_sub] using sub_le_sub hl hr
  have hl' := congrArg (fun v : E3 => v 0) s.left_eq
  have hr' := congrArg (fun v : E3 => v 0) s.right_eq
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hl' hr'
  have heq : (X 0 : E3) 0 - (X 2 : E3) 0 = 2 * s.halfLength * s.direction 0 := by
    linarith only [hl', hr']
  rw [heq] at hδ
  have hprod : 0 ≤ 2 * s.halfLength * s.direction 0 := (Rat.cast_nonneg.mpr hgap).trans hδ
  have hpos : 0 < 2 * s.halfLength := by positivity [s.halfLength_pos]
  have hdir : 0 ≤ s.direction 0 := nonneg_of_mul_nonneg_right hprod hpos
  have hscale : 2 * s.halfLength ≤ 1 + (R : ℝ) := by
    nlinarith only [hR, sq_nonneg (s.halfLength - 1)]
  have hden : 0 < 1 + (R : ℝ) := hpos.trans_le hscale
  have hquot : (referenceAxisGap b : ℝ) / (1 + R) ≤ s.direction 0 := by
    apply (div_le_iff₀ hden).2
    rw [mul_comm]
    exact hδ.trans (mul_le_mul_of_nonneg_right hscale hdir)
  have hinner : ⟪(tbp 0 : E3), s.direction⟫_ℝ = s.direction 0 := by
    rw [tbp_axis_left]
    norm_num [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply]
  rw [norm_sub_sq_real, SphericalGeometry.sphere_norm, s.direction_unit, hinner]
  simp only [referenceAxisError, Rat.cast_sub, Rat.cast_div, Rat.cast_mul,
    Rat.cast_add, Rat.cast_ofNat, Rat.cast_one]
  rw [mul_div_assoc]
  linarith only [hquot]

/-- A dyadic enclosure for either nonpolar reference point in the stereographic chart. -/
def referenceRingRect (upper : Bool) : Rect :=
  if upper then rect (2^36) 0 0 39675208392 39675208393
  else rect (2^36) 0 0 (-39675208393) (-39675208392)

private noncomputable def referenceY (upper : Bool) : ℝ :=
  if upper then Real.sqrt 3 / 3 else -(Real.sqrt 3 / 3)

private theorem referenceRingRect_mem (upper : Bool) : (referenceRingRect upper).Contains (0, referenceY upper) := by
  have hlo : (39675208392 : ℝ) / 68719476736 ≤ Real.sqrt 3 / 3 := by
    apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
    rw [sqrt3_div_three_sq]
    norm_num
  have hhi : Real.sqrt 3 / 3 ≤ (39675208393 : ℝ) / 68719476736 := by
    apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
    rw [sqrt3_div_three_sq]
    norm_num
  cases upper <;> norm_num [referenceRingRect, Rect.Contains, rect, referenceY] <;>
    constructor <;> linarith only [hlo, hhi]

def referenceRingErrorAt (r : Rect) (upper : Bool) : ℚ :=
  3 * (diffBounds r (referenceRingRect upper)).2 / (1 + (normBounds r).1)

private theorem referenceRingErrorAt_sound {r : Rect} {u : ℝ × ℝ} (hr : r.Contains u) (upper : Bool) :
    ‖(inverseStereo (plane u.1 u.2) : E3) - (inverseStereo (plane 0 (referenceY upper)) : E3)‖ ^ 2
      ≤ (referenceRingErrorAt r upper : ℝ) := by
  let p := plane u.1 u.2
  let q := plane 0 (referenceY upper)
  have hq : 1 + ‖q‖ ^ 2 = 4 / 3 := by
    rw [plane_norm_sq]
    cases upper <;> norm_num [q, referenceY, plane_zero, plane_one, sqrt3_div_three_sq]
  have hden : (1 : ℝ) + (normBounds r).1 ≤ 1 + ‖p‖ ^ 2 := add_le_add_right (normBounds_mem hr).1 _
  have hpos : (0 : ℝ) < 1 + (normBounds r).1 := by
    have h := (Rat.cast_nonneg (K := ℝ)).mpr (sumSquares_nonneg r.xlo r.xhi r.ylo r.yhi)
    change (0 : ℝ) ≤ (normBounds r).1 at h
    positivity
  have hdist := (diffBounds_mem hr (referenceRingRect_mem upper)).2
  change dist p q ^ 2 ≤ (diffBounds r (referenceRingRect upper)).2 at hdist
  have hupper := (sq_nonneg (dist p q)).trans hdist
  change ‖(inverseStereo p : E3) - (inverseStereo q : E3)‖ ^ 2 ≤ _
  have h := chordSq_inverseStereo p q
  rw [chordSq, dist_eq_norm, hq] at h
  rw [h]
  simp only [referenceRingErrorAt, Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_one]
  calc
    _ = 3 * dist p q ^ 2 / (1 + ‖p‖ ^ 2) := by
      have hne : (1 : ℝ) + ‖p‖ ^ 2 ≠ 0 := by positivity
      field_simp [hne]
    _ ≤ 3 * (diffBounds r (referenceRingRect upper)).2 / (1 + ‖p‖ ^ 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdist (by norm_num)) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hupper) hpos hden

/-- The sum of the squared reference errors of the two finite points in the ring. -/
def referenceRingError (b : Block) : ℚ := referenceRingErrorAt (b 1) false + referenceRingErrorAt (b 3) true

theorem referenceRingError_sound {b : Block} {x : Configuration} (hx : Contains b x) :
    ‖(avatar (parametersOf x) 1 : E3) - (tbp 1 : E3)‖ ^ 2 +
      ‖(avatar (parametersOf x) 3 : E3) - (tbp 3 : E3)‖ ^ 2 ≤ (referenceRingError b : ℝ) := by
  have h₁ := referenceRingErrorAt_sound (hx 1) false
  have h₃ := referenceRingErrorAt_sound (hx 3) true
  have e₁ : (tbp 1 : E3) = inverseStereo (plane 0 (referenceY false)) := by
    change (avatar tbpAvatar ((1 : Fin 4).castSucc) : E3) = _
    rw [avatar_castSucc]
    rfl
  have e₃ : (tbp 3 : E3) = inverseStereo (plane 0 (referenceY true)) := by
    change (avatar tbpAvatar ((3 : Fin 4).castSucc) : E3) = _
    rw [avatar_castSucc]
    rfl
  rw [e₁, e₃]
  simp only [referenceRingError, Rat.cast_add]
  exact add_le_add h₁ h₃

end FivePointEnergy.Tasks.G6.LocalNormalForm
