module

public import FivePointEnergy.Tasks.G6.LocalNormalForm.Core
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Frame perturbation and the two-pole and three-ring energy bounds. -/

open scoped BigOperators InnerProductSpace

set_option Elab.async false

@[expose] public section

namespace FivePointEnergy.Tasks.G6.LocalNormalForm

open FivePointEnergy.TaskStatements.G6

noncomputable def dotSquareSum (a b c v : E3) : ℝ :=
  ⟪a, v⟫_ℝ ^ 2 + ⟪b, v⟫_ℝ ^ 2 + ⟪c, v⟫_ℝ ^ 2

theorem dotSquareSum_le (a b c v : E3) :
    dotSquareSum a b c v ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) * ‖v‖ ^ 2 := by
  have single (x : E3) : ⟪x, v⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs ⟪x, v⟫_ℝ]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  unfold dotSquareSum
  nlinarith only [single a, single b, single c]

theorem dotSquareSum_perturb (a b c a₀ b₀ c₀ v : E3) {η : ℝ} (hη : 0 < η) :
    (1 - η) * dotSquareSum a₀ b₀ c₀ v - (η⁻¹ - 1) * dotSquareSum (a - a₀) (b - b₀) (c - c₀) v ≤
      dotSquareSum a b c v := by
  have w (x x₀ : E3) :
      (1 - η) * ⟪x₀, v⟫_ℝ ^ 2 - (η⁻¹ - 1) * ⟪x - x₀, v⟫_ℝ ^ 2 ≤ ⟪x, v⟫_ℝ ^ 2 := by
    have h := weighted_square ⟪x₀, v⟫_ℝ ⟪x - x₀, v⟫_ℝ η hη
    rw [← inner_add_left, add_sub_cancel] at h
    exact h
  unfold dotSquareSum
  nlinarith only [w a a₀, w b b₀, w c c₀]

theorem dotSquareSum_project (a b c e w : E3) (z : ℝ) {η : ℝ} (hη : 0 < η) :
    (1 - η) * dotSquareSum a b c w - (η⁻¹ - 1) * z ^ 2 * dotSquareSum a b c e ≤
      dotSquareSum a b c (w + z • e) := by
  unfold dotSquareSum
  simp only [inner_add_right, real_inner_smul_right]
  nlinarith only [weighted_square ⟪a, w⟫_ℝ (z * ⟪a, e⟫_ℝ) η hη,
    weighted_square ⟪b, w⟫_ℝ (z * ⟪b, e⟫_ℝ) η hη,
    weighted_square ⟪c, w⟫_ℝ (z * ⟪c, e⟫_ℝ) η hη]

/-- Transfer the equilateral frame bound to a perturbed ring and a perturbed plane. -/
theorem ring_frame_of_perturbation {a b c a₀ b₀ c₀ e e₀ : E3}
    (href : ∀ v : E3, dotSquareSum a₀ b₀ c₀ v = (3 / 2) * (‖v‖ ^ 2 - ⟪e₀, v⟫_ℝ ^ 2))
    {E M η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) (hE : ‖e₀ - e‖ ^ 2 ≤ E)
    (hM : ‖a - a₀‖ ^ 2 + ‖b - b₀‖ ^ 2 + ‖c - c₀‖ ^ 2 ≤ M)
    (v : E3) (hv : ⟪e, v⟫_ℝ = 0) :
    ((1 - η) * (3 / 2) * (1 - E) - (η⁻¹ - 1) * M) * ‖v‖ ^ 2 ≤ dotSquareSum a b c v := by
  have hηinv : 0 ≤ η⁻¹ - 1 := sub_nonneg.mpr (one_le_inv₀ hη |>.2 hη₁)
  have herr := dotSquareSum_le (a - a₀) (b - b₀) (c - c₀) v
  have h₁ : ⟪e₀, v⟫_ℝ ^ 2 ≤ E * ‖v‖ ^ 2 := by
    have eq : ⟪e₀, v⟫_ℝ = ⟪e₀ - e, v⟫_ℝ := by rw [inner_sub_left,hv,sub_zero]
    rw [eq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hE (sq_nonneg ‖v‖))
    rw [← mul_pow, ← sq_abs ⟪e₀ - e, v⟫_ℝ]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have h₂ := dotSquareSum_perturb a b c a₀ b₀ c₀ v hη
  rw [href] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ (1 - η) * (3 / 2 : ℝ) by positivity [sub_nonneg.mpr hη₁])
  have h₄ := mul_le_mul_of_nonneg_left (herr.trans (mul_le_mul_of_nonneg_right hM (sq_nonneg ‖v‖))) hηinv
  nlinarith only [h₂,h₃,h₄]

/-- Bound the three ring residuals using in-plane and axial centroid components. -/
theorem ring_residual_lower {a b c e w : E3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (he : ‖e‖ = 1) (hwe : ⟪w, e⟫_ℝ = 0) {z C Z Q η : ℝ}
    (hcent : a + b + c = w + z • e) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hFrame : C * ‖w‖ ^ 2 ≤ dotSquareSum a b c w) (hZ : dotSquareSum a b c e ≤ Z)
    (hQ : ‖a + b + c‖ ^ 2 ≤ Q) :
    (4 * (1 - η) * C - Q) * ‖w‖ ^ 2 - (4 * (η⁻¹ - 1) * Z + Q) * z ^ 2 ≤
      ringResidual a b ^ 2 + ringResidual a c ^ 2 + ringResidual b c ^ 2 := by
  have hηinv : 0 ≤ η⁻¹ - 1 := sub_nonneg.mpr (one_le_inv₀ hη |>.2 hη₁)
  have hproj := dotSquareSum_project a b c e w z hη
  have hFrame' := mul_le_mul_of_nonneg_left hFrame (sub_nonneg.mpr hη₁)
  have hZ' := mul_le_mul_of_nonneg_left hZ (mul_nonneg hηinv (sq_nonneg z))
  have hsq : ‖a + b + c‖ ^ 2 = ‖w‖ ^ 2 + z ^ 2 := by
    rw [hcent, norm_add_sq_real, real_inner_smul_right, hwe, norm_smul, he, mul_one]
    simp
  have hfour : ‖a + b + c‖ ^ 4 ≤ Q * (‖w‖ ^ 2 + z ^ 2) := by
    rw [show ‖a + b + c‖ ^ 4 = ‖a + b + c‖ ^ 2 * ‖a + b + c‖ ^ 2 by ring]
    exact (mul_le_mul_of_nonneg_right hQ (sq_nonneg ‖a + b + c‖)).trans_eq (congrArg (Q * ·) hsq)
  have heq := ringResidual_squares a b c ha hb hc
  change _ = 4 * dotSquareSum a b c (a + b + c) - _ at heq
  rw [hcent] at heq
  rw [hcent] at hfour
  nlinarith only [hproj,hFrame',hZ',hfour,heq]


/-- The chord base written using the two sphere points. -/
noncomputable def base (a b : E3) : ℝ := 2 + 2 * ⟪a, b⟫_ℝ

noncomputable def pointEnergy (p : PotentialId) (a b : E3) : ℝ :=
  p.potential (4 - base a b)

theorem potentialCofactor_nonneg (p : PotentialId) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    0 ≤ potentialCofactor p t u := by
  have h1 := tangentCofactor_nonneg 1 ht hu
  have h2 := tangentCofactor_nonneg 2 ht hu
  have h3 := tangentCofactor_nonneg 3 ht hu
  have h4 := tangentCofactor_nonneg 4 ht hu
  have h8 := tangentCofactor_nonneg 8 ht hu
  cases p <;> simp only [potentialCofactor] <;> positivity

/-- A ring pair has the tangent at one and a positive quadratic residual. -/
theorem ring_pair_lower (p : PotentialId) (a b : E3) {l : ℝ} (hl : 0 ≤ l) (hab : l ≤ base a b) :
    p.potential 3 + PairTangent.slope p 1 * ringResidual a b +
      potentialCofactor p 1 l * ringResidual a b ^ 2 ≤ pointEnergy p a b := by
  have e : base a b - 1 = ringResidual a b := by unfold base ringResidual; ring
  have h := potential_tangent_lower p (t := 1) (by norm_num) hl hab
  simpa only [e, pointEnergy, show (4 : ℝ) - 1 = 3 by norm_num] using h

/-- Sum the three linear tangents over the ring. -/
theorem ring_energy_lower (p : PotentialId) (a b c : E3) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    {l : ℝ} (hl : 0 ≤ l) (hab : l ≤ base a b) (hac : l ≤ base a c) (hbc : l ≤ base b c) :
    3 * p.potential 3 + PairTangent.slope p 1 * ‖a + b + c‖ ^ 2 + potentialCofactor p 1 l *
      (ringResidual a b ^ 2 + ringResidual a c ^ 2 + ringResidual b c ^ 2) ≤
      pointEnergy p a b + pointEnergy p a c + pointEnergy p b c := by
  have e := congrArg ((PairTangent.slope p 1) * ·) (ringResidual_sum a b c ha hb hc)
  linear_combination ring_pair_lower p a b hl hab + ring_pair_lower p a c hl hac +
    ring_pair_lower p b c hl hbc - e

/-- The cross energy of both poles with a ring point uses one mixed tangent and two squares. -/
theorem cross_pair_lower (p : PotentialId) (v e q : E3) (r : ℝ) {l : ℝ} (hl : 0 ≤ l)
    (hplus : l ≤ base (v + r • e) q) (hminus : l ≤ base (v - r • e) q) :
    2 * p.potential 2 + 4 * PairTangent.slope p 2 * ⟪v, q⟫_ℝ +
      8 * potentialCofactor p 2 l * (⟪v, q⟫_ℝ ^ 2 + r ^ 2 * ⟪e, q⟫_ℝ ^ 2) ≤
      pointEnergy p (v + r • e) q + pointEnergy p (v - r • e) q := by
  have hp := potential_tangent_lower p (t := 2) (by norm_num) hl hplus
  have hm := potential_tangent_lower p (t := 2) (by norm_num) hl hminus
  have el : (base (v + r • e) q - 2) + (base (v - r • e) q - 2) = 4 * ⟪v, q⟫_ℝ := by
    unfold base
    rw [inner_add_left, inner_sub_left]
    ring
  have eq : (base (v + r • e) q - 2) ^ 2 + (base (v - r • e) q - 2) ^ 2 =
      8 * (⟪v, q⟫_ℝ ^ 2 + r ^ 2 * ⟪e, q⟫_ℝ ^ 2) := by
    simp only [base, add_sub_cancel_left]
    exact pole_pair_squares v e q r
  have hl' := congrArg ((PairTangent.slope p 2) * ·) el
  have hq' := congrArg ((potentialCofactor p 2 l) * ·) eq
  change _ ≤ pointEnergy p (v + r • e) q at hp
  change _ ≤ pointEnergy p (v - r • e) q at hm
  norm_num only [show (4 : ℝ) - 2 = 2 by norm_num] at hp hm
  linear_combination hp + hm - hl' - hq'

theorem norm_add_smul_sq_of_orthogonal {v e : E3} (hv : ⟪v, e⟫_ℝ = 0) (he : ‖e‖ = 1)
    (z : ℝ) : ‖v + z • e‖ ^ 2 = ‖v‖ ^ 2 + z ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, hv, norm_smul, he, mul_one]
  simp

structure PoleAxis (a b : E3) where
  midpoint : E3
  direction : E3
  halfLength : ℝ
  direction_unit : ‖direction‖ = 1
  midpoint_orthogonal : ⟪midpoint, direction⟫_ℝ = 0
  halfLength_pos : 0 < halfLength
  norm_eq : ‖midpoint‖ ^ 2 + halfLength ^ 2 = 1
  left_eq : a = midpoint + halfLength • direction
  right_eq : b = midpoint - halfLength • direction

noncomputable def PoleAxis.ofUnit {a b : E3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) : PoleAxis a b := by
  let d := ‖a - b‖
  let r := d / 2
  let e := d⁻¹ • (a - b)
  let v : E3 := (1 / 2 : ℝ) • (a + b)
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have he : ‖e‖ = 1 := by
    rw [show e = d⁻¹ • (a - b) by rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hd)]
    exact inv_mul_cancel₀ hd.ne'
  have hve : ⟪v, e⟫_ℝ = 0 := by
    dsimp [v,e]
    simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
      real_inner_self_eq_norm_sq, ha, hb]
    rw [real_inner_comm b a]
    ring
  have hre : r • e = (1 / 2 : ℝ) • (a - b) := by
    rw [show e = d⁻¹ • (a - b) by rfl, smul_smul]
    congr 1
    dsimp [r]
    field_simp
  have hleft : a = v + r • e := by rw [hre]; dsimp [v]; module
  have hright : b = v - r • e := by rw [hre]; dsimp [v]; module
  have hnorm := norm_add_smul_sq_of_orthogonal hve he r
  rw [← hleft, ha] at hnorm
  exact ⟨v, e, r, he, hve, div_pos hd (by norm_num), by linarith, hleft, hright⟩

/-- The base on the axis pair is four times its squared midpoint. -/
theorem PoleAxis.base_eq {a b : E3} (s : PoleAxis a b) : base a b = 4 * ‖s.midpoint‖ ^ 2 := by
  obtain ⟨v,e,r,he,hve,hr,hn,ha,hb⟩ := s
  dsimp only
  unfold base
  rw [ha,hb]
  simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hve]
  have hev : ⟪e, v⟫_ℝ = 0 := by simpa only [real_inner_comm e v] using hve
  simp only [hev, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  nlinarith only [hn]


end FivePointEnergy.Tasks.G6.LocalNormalForm
