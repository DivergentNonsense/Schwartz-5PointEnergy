module

public import FivePointEnergy.Geometry.EnergyFacts
import FivePointEnergy.Tasks.G1.Task_G1_5.Stationary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! First and second moments of five unit vectors in a closed coordinate hemisphere. -/

open scoped BigOperators InnerProductSpace

public section

namespace FivePointEnergy.Tasks.G6.HemisphereMoment

private noncomputable def moment (X : Config 5) (k l : Fin 3) : ℝ :=
  ∑ i, (X i : E3) k * (X i : E3) l

private theorem trace_eq (X : Config 5) : ∑ k, moment X k k = 5 := by
  unfold moment
  rw [Finset.sum_comm]
  have unit (i : Fin 5) : ∑ k, (X i : E3) k * (X i : E3) k = 1 := by
    simpa only [PiLp.inner_apply, Real.inner_apply] using
      (show ⟪(X i : E3), (X i : E3)⟫_ℝ = 1 by simp)
  simp [unit]

private theorem gram_sq (X : Config 5) :
    (∑ i : Fin 5, ∑ j : Fin 5, ⟪(X i : E3), (X j : E3)⟫_ℝ ^ 2) =
      ∑ k : Fin 3, ∑ l : Fin 3, moment X k l ^ 2 := by
  let f (i j : Fin 5) (k l : Fin 3) :=
    ((X i : E3) k * (X i : E3) l) * ((X j : E3) k * (X j : E3) l)
  have entry (i j : Fin 5) : ⟪(X i : E3), (X j : E3)⟫_ℝ ^ 2 = ∑ k, ∑ l, f i j k l := by
    simp only [PiLp.inner_apply, Real.inner_apply, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by dsimp [f]; ring
  simp_rw [entry]
  calc
    _ = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
      conv_lhs => enter [2,i]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      conv_lhs => enter [2,i]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.sum_comm]
      simp only [f, moment, sq, Finset.mul_sum, Finset.sum_mul]

private theorem second_energy (X : Config 5) :
    energy (G 2) X = 10 + 4 * (energy (G 1) X - 15) +
      2 * ∑ k : Fin 3, ∑ l : Fin 3, moment X k l ^ 2 := by
  have h := FivePointEnergy.Tasks.G1.Task_G1_5.Stationary.orderedEnergy_eq X
  unfold FivePointEnergy.Tasks.G1.Task_G1_5.Stationary.orderedEnergy at h
  have expand (x : ℝ) : (1+x)^2 = 1 + 2*x + x^2 := by ring
  simp only [expand, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
  have hi : (∑ i, ∑ j, ⟪(X i : E3), (X j : E3)⟫_ℝ) =
      ⟪∑ i, (X i : E3), ∑ j, (X j : E3)⟫_ℝ := by rw [sum_inner]; simp only [inner_sum]
  rw [gram_sq, hi] at h
  rw [real_inner_self_eq_norm_sq] at h
  rw [energy_G2_eq_tumanovEnergy, energy_G1_eq]
  norm_num at h ⊢
  linarith only [h]

private theorem diagonal_le (X : Config 5) (k : Fin 3) :
    moment X k k ^ 2 + (5 - moment X k k)^2/2 ≤
      ∑ a : Fin 3, ∑ b : Fin 3, moment X a b ^ 2 := by
  have diag : ∑ a : Fin 3, moment X a a ^ 2 ≤ ∑ a : Fin 3, ∑ b : Fin 3, moment X a b ^ 2 :=
    Finset.sum_le_sum fun a _ => Finset.single_le_sum (fun b _ => sq_nonneg (moment X a b))
      (Finset.mem_univ a)
  apply le_trans _ diag
  have ht := trace_eq X
  simp only [Fin.sum_univ_three] at ht ⊢
  rw [← ht]
  fin_cases k <;> norm_num <;> nlinarith [sq_nonneg (moment X 0 0 - moment X 1 1),
    sq_nonneg (moment X 1 1 - moment X 2 2), sq_nonneg (moment X 0 0 - moment X 2 2)]

/-- A common closed hemisphere controls the centroid and the squared frame potential
through the sum of squared coordinates in its normal direction. -/
theorem bounds (X : Config 5) (k : Fin 3) (h : ∀ i, 0 ≤ (X i : E3) k) :
    ∃ v : ℝ, 15 + v^2 ≤ energy (G 1) X ∧
      10 + 4 * (energy (G 1) X - 15) + 2 * (v^2 + (5-v)^2/2) ≤ energy (G 2) X := by
  refine ⟨moment X k k, ?_, ?_⟩
  · have upper (i : Fin 5) : (X i : E3) k ≤ 1 := by
      have := PiLp.norm_apply_le (X i : E3) k
      simpa [Real.norm_eq_abs, abs_of_nonneg (h i)] using this
    have hv : moment X k k ≤ ∑ i, (X i : E3) k :=
      Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (h i) (upper i)
    have hv0 : 0 ≤ moment X k k := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hsum : (∑ i, (X i : E3) k) = (∑ i, (X i : E3)) k := by simp
    rw [hsum] at hv
    have hn := PiLp.norm_apply_le (∑ i, (X i : E3)) k
    rw [Real.norm_eq_abs, abs_of_nonneg (hv0.trans hv)] at hn
    have hsq := pow_le_pow_left₀ hv0 (hv.trans hn) 2
    rw [energy_G1_eq]
    norm_num
    linarith only [hsq]
  · rw [second_energy]
    linarith only [diagonal_le X k]

end FivePointEnergy.Tasks.G6.HemisphereMoment
