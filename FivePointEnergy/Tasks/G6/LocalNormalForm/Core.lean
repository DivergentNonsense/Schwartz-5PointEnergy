module

public import FivePointEnergy.Tasks.G6.PairTangent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pair polynomial tangent remainders and ring residual identities. -/

open scoped BigOperators InnerProductSpace

set_option Elab.async false

@[expose] public section

namespace FivePointEnergy.Tasks.G6.LocalNormalForm

open FivePointEnergy.TaskStatements.G6

/-- A weighted form of the reverse triangle estimate for squares. -/
theorem weighted_square (a b η : ℝ) (hη : 0 < η) :
    (1 - η) * a ^ 2 - (η⁻¹ - 1) * b ^ 2 ≤ (a + b) ^ 2 := by
  have e : η * ((a + b) ^ 2 - ((1 - η) * a ^ 2 - (η⁻¹ - 1) * b ^ 2)) =
      (η * a + b) ^ 2 := by
    field_simp
    ring
  have hp : 0 ≤ η * ((a + b) ^ 2 - ((1 - η) * a ^ 2 - (η⁻¹ - 1) * b ^ 2)) :=
    e ▸ sq_nonneg _
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hη).mp hp)

/-- The ring residuals are the three pair bases measured from one. -/
noncomputable def ringResidual (a b : E3) : ℝ := 1 + 2 * ⟪a, b⟫_ℝ

/-- The sum of the three ring residuals measures the squared centroid. -/
theorem ringResidual_sum (a b c : E3) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    ringResidual a b + ringResidual a c + ringResidual b c = ‖a + b + c‖ ^ 2 := by
  unfold ringResidual
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq, ha, hb, hc]
  rw [real_inner_comm b a, real_inner_comm c a, real_inner_comm c b]
  ring

/-- The squared ring residuals can be expressed through three centroid projections. -/
theorem ringResidual_squares (a b c : E3) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    let Q := a + b + c
    ringResidual a b ^ 2 + ringResidual a c ^ 2 + ringResidual b c ^ 2 =
      4 * (⟪a, Q⟫_ℝ ^ 2 + ⟪b, Q⟫_ℝ ^ 2 + ⟪c, Q⟫_ℝ ^ 2) - ‖Q‖ ^ 4 := by
  dsimp only
  have hs := ringResidual_sum a b c ha hb hc
  unfold ringResidual at hs ⊢
  rw [show ‖a + b + c‖ ^ 4 = (‖a + b + c‖ ^ 2) ^ 2 by ring, ← hs]
  simp only [inner_add_right, real_inner_self_eq_norm_sq, ha, hb, hc]
  rw [real_inner_comm b a, real_inner_comm c a, real_inner_comm c b]
  ring

/-- Two moving poles cancel their opposite axial displacements when paired with one ring point. -/
theorem pole_pair_squares (p e q : E3) (r : ℝ) :
    (2 * ⟪p + r • e, q⟫_ℝ) ^ 2 + (2 * ⟪p - r • e, q⟫_ℝ) ^ 2 =
      8 * (⟪p, q⟫_ℝ ^ 2 + r ^ 2 * ⟪e, q⟫_ℝ ^ 2) := by
  rw [inner_add_left, inner_sub_left, real_inner_smul_left]
  ring

/-- Exact cofactor for the tangent residual of the monomial of degree `n + 2`. -/
noncomputable def tangentCofactor : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | n + 1, t, u => u * tangentCofactor n t u + ((n : ℝ) + 2) * t ^ (n + 1)

theorem tangent_factor (n : ℕ) (t u : ℝ) :
    u ^ (n + 2) - t ^ (n + 2) - ((n : ℝ) + 2) * t ^ (n + 1) * (u - t) =
      (u - t) ^ 2 * tangentCofactor n t u := by
  induction n with
  | zero => simp [tangentCofactor]; ring
  | succ n ih =>
    calc
      _ = u * (u ^ (n + 2) - t ^ (n + 2) - ((n : ℝ) + 2) * t ^ (n + 1) * (u - t)) +
          (u - t) ^ 2 * ((n : ℝ) + 2) * t ^ (n + 1) := by
        simp only [Nat.succ_add, Nat.cast_succ, pow_succ]
        ring
      _ = _ := by rw [ih, tangentCofactor]; ring

theorem tangentCofactor_nonneg (n : ℕ) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    0 ≤ tangentCofactor n t u := by
  induction n with
  | zero => simp [tangentCofactor]
  | succ n ih => simp only [tangentCofactor]; positivity

theorem tangentCofactor_mono (n : ℕ) {t u v : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (huv : u ≤ v) :
    tangentCofactor n t u ≤ tangentCofactor n t v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tangentCofactor]
    exact add_le_add (mul_le_mul huv ih (tangentCofactor_nonneg n ht hu) (hu.trans huv)) le_rfl

/-- The tangent cofactor for each auxiliary polynomial in the chord base. -/
noncomputable def potentialCofactor (p : PotentialId) (t u : ℝ) : ℝ :=
  match p with
  | .g3 => tangentCofactor 1 t u
  | .g4 => tangentCofactor 2 t u
  | .g5Flat => tangentCofactor 3 t u
  | .g6 => tangentCofactor 4 t u
  | .g10Sharp => tangentCofactor 8 t u + 13 * tangentCofactor 3 t u + 68
  | .g10SharpSharp => tangentCofactor 8 t u + 28 * tangentCofactor 3 t u + 102

theorem potentialCofactor_mono (p : PotentialId) {t u v : ℝ}
    (ht : 0 ≤ t) (hu : 0 ≤ u) (huv : u ≤ v) :
    potentialCofactor p t u ≤ potentialCofactor p t v := by
  cases p <;> simp only [potentialCofactor]
  all_goals first
    | exact tangentCofactor_mono _ ht hu huv
    | exact add_le_add (add_le_add (tangentCofactor_mono 8 ht hu huv)
        (mul_le_mul_of_nonneg_left (tangentCofactor_mono 3 ht hu huv) (by norm_num))) le_rfl

theorem potential_tangent_factor (p : PotentialId) (t u : ℝ) :
    p.potential (4 - u) - p.potential (4 - t) - PairTangent.slope p t * (u - t) =
      (u - t) ^ 2 * potentialCofactor p t u := by
  have h3 := tangent_factor 1 t u
  have h4 := tangent_factor 2 t u
  have h5 := tangent_factor 3 t u
  have h6 := tangent_factor 4 t u
  have h10 := tangent_factor 8 t u
  norm_num at h3 h4 h5 h6 h10
  cases p <;> simp [PotentialId.potential, Contracts.Auxiliary.potential, G,
    PairTangent.slope, potentialCofactor] <;>
    nlinarith only [h3,h4,h5,h6,h10]

/-- A tangent remainder with its quadratic coefficient evaluated at a pair lower bound. -/
theorem potential_tangent_lower (p : PotentialId) {t u l : ℝ}
    (ht : 0 ≤ t) (hl : 0 ≤ l) (hu : l ≤ u) :
    p.potential (4 - t) + PairTangent.slope p t * (u - t) +
      potentialCofactor p t l * (u - t) ^ 2 ≤ p.potential (4 - u) := by
  have h := potential_tangent_factor p t u
  have hm := mul_le_mul_of_nonneg_right (potentialCofactor_mono p ht hl hu) (sq_nonneg (u - t))
  nlinarith only [h,hm]

/-- A scalar gap from the positive definite two-dimensional comparison. -/
theorem shape_gap {A C D B p w z : ℝ} (hA : 0 < A) (hD : 0 < D)
    (hdet : B ^ 2 < A * C) (hz : 0 ≤ z)
    (hne : p ≠ 0 ∨ w ≠ 0 ∨ z ≠ 0) :
    0 < A * p ^ 2 - 2 * B * p * w + C * w ^ 2 + D * z := by
  let k := A * C - B ^ 2
  have hk : 0 < k := sub_pos.mpr hdet
  have en : A * (A * p ^ 2 - 2 * B * p * w + C * w ^ 2 + D * z) =
      (A * p - B * w)^2 + k * w^2 + A * D * z := by dsimp [k]; ring
  apply (mul_pos_iff_of_pos_left hA).mp
  rw [en]
  have h₁ := sq_nonneg (A * p - B * w)
  have h₂ := mul_nonneg hk.le (sq_nonneg w)
  have h₃ := mul_nonneg (mul_nonneg hA.le hD.le) hz
  rcases eq_or_ne w 0 with rfl | hw
  · rcases eq_or_ne z 0 with rfl | hz'
    · have hp : p ≠ 0 := by simpa using hne
      simpa using sq_pos_of_ne_zero (mul_ne_zero hA.ne' hp)
    · linarith only [h₁, h₂, mul_pos (mul_pos hA hD) (lt_of_le_of_ne hz (Ne.symm hz'))]
  · linarith only [h₁, h₃, mul_pos hk (sq_pos_of_ne_zero hw)]


end FivePointEnergy.Tasks.G6.LocalNormalForm
