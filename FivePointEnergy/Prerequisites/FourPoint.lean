module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

open scoped InnerProductSpace

namespace FivePointEnergy

/-- Sum over the six unordered pairs of labels. The argument of the potential is
\(1 + \langle p_i, p_j\rangle\), even when the labelled points coincide. -/
@[expose] public noncomputable def fourPointInnerEnergy (F : ℝ → ℝ) (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  F (1 + ⟪p 0, p 1⟫_ℝ) + F (1 + ⟪p 0, p 2⟫_ℝ) + F (1 + ⟪p 0, p 3⟫_ℝ) +
    F (1 + ⟪p 1, p 2⟫_ℝ) + F (1 + ⟪p 1, p 3⟫_ℝ) + F (1 + ⟪p 2, p 3⟫_ℝ)

/-- The linear pair energy records the squared norm of the vector sum. -/
public theorem fourPointInnerEnergy_id_eq (p : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (hp : ∀ i, ‖p i‖ = 1) :
    fourPointInnerEnergy id p = 4 + ‖p 0 + p 1 + p 2 + p 3‖ ^ 2 / 2 := by
  have hself (i : Fin 4) : ⟪p i, p i⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hp i, one_pow]
  rw [← real_inner_self_eq_norm_sq]
  simp only [fourPointInnerEnergy, id_eq, inner_add_left, inner_add_right, hself]
  rw [real_inner_comm (p 0) (p 1), real_inner_comm (p 0) (p 2),
    real_inner_comm (p 0) (p 3), real_inner_comm (p 1) (p 2),
    real_inner_comm (p 1) (p 3), real_inner_comm (p 2) (p 3)]
  ring

private theorem fourPointInnerEnergy_support (F : ℝ → ℝ) (a b : ℝ) (ha : 0 ≤ a)
    (hF : ∀ t : ℝ, 0 ≤ t → a * t + b ≤ F t)
    (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) (hp : ∀ i, ‖p i‖ = 1) :
    4 * a + 6 * b ≤ fourPointInnerEnergy F p := by
  have hpair (i j : Fin 4) :
      a * (1 + ⟪p i, p j⟫_ℝ) + b ≤ F (1 + ⟪p i, p j⟫_ℝ) := by
    apply hF
    have h := abs_real_inner_le_norm (p i) (p j)
    rw [hp i, hp j, one_mul] at h
    linarith only [(abs_le.mp h).1]
  have hsum : (4 : ℝ) ≤ fourPointInnerEnergy id p := by
    rw [fourPointInnerEnergy_id_eq p hp]
    linarith only [sq_nonneg ‖p 0 + p 1 + p 2 + p 3‖]
  calc
    4 * a + 6 * b ≤ a * fourPointInnerEnergy id p + 6 * b := by
      linarith only [mul_le_mul_of_nonneg_left hsum ha]
    _ ≤ fourPointInnerEnergy F p := by
      unfold fourPointInnerEnergy
      simp only [id_eq]
      linarith only [hpair 0 1, hpair 0 2, hpair 0 3, hpair 1 2, hpair 1 3, hpair 2 3]

/-- The tetrahedral lower bound for Tumanov's squared inner-product potential. -/
public theorem fourPointInnerEnergy_sq_ge (p : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (hp : ∀ i, ‖p i‖ = 1) :
    (8 : ℝ) / 3 ≤ fourPointInnerEnergy (fun t => t ^ 2) p := by
  calc
    (8 : ℝ) / 3 = 4 * (4 / 3) + 6 * (-4 / 9) := by norm_num
    _ ≤ fourPointInnerEnergy (fun t => t ^ 2) p := by
      apply fourPointInnerEnergy_support _ _ _ (by norm_num) _ p hp
      intro t _
      nlinarith only [sq_nonneg (t - 2 / 3)]

/-- The four-point bound for the cubic potential \(G_3(r)=(4-r^2)^3\).
For unit points the quantity \(4-r^2\) equals \(2(1+\langle p_i,p_j\rangle)\). -/
public theorem fourPointG3_ge (p : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (hp : ∀ i, ‖p i‖ = 1) :
    (128 : ℝ) / 9 ≤ fourPointInnerEnergy (fun t => (2 * t) ^ 3) p := by
  calc
    (128 : ℝ) / 9 = 4 * (32 / 3) + 6 * (-128 / 27) := by norm_num
    _ ≤ fourPointInnerEnergy (fun t => (2 * t) ^ 3) p := by
      apply fourPointInnerEnergy_support _ _ _ (by norm_num) _ p hp
      intro t ht
      have ht' : 0 ≤ t + 4 / 3 := by linarith only [ht]
      nlinarith only [mul_nonneg (sq_nonneg (t - 2 / 3)) ht']

end FivePointEnergy

