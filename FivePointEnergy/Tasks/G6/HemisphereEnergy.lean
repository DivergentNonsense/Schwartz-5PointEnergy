module

public import FivePointEnergy.Tasks.G6.PairTangent
public import FivePointEnergy.Tasks.G6.HemisphereMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A quadratic minorant in the chord base for each potential. -/

public section
namespace FivePointEnergy.Tasks.G6.HemisphereEnergy

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open scoped BigOperators

/-- Coefficients of the lower bound A t² − B t obtained at t = 2. -/
private def coeff (p : PotentialId) : ℕ × ℕ :=
  match p with
  | .g3 => (4, 4)
  | .g4 => (12, 16)
  | .g5Flat => (32, 73)
  | .g6 => (80, 128)
  | .g10Sharp => (2788, 4720)
  | .g10SharpSharp => (3302, 5440)

private theorem minorant (p : PotentialId) {t : ℝ} (ht : 0 ≤ t) :
    (coeff p).1 * t^2 - (coeff p).2 * t ≤ p.potential (4 - t) := by
  have h (n : ℕ) := mul_nonneg ht (PairTangent.power_tangent n (b := 2) (by norm_num) ht)
  have h3 := h 1
  have h4 := h 2
  have h5 := h 3
  have h6 := h 4
  have h10 := h 8
  norm_num at h3 h4 h5 h6 h10
  cases p <;> norm_num [coeff, PotentialId.potential, Contracts.Auxiliary.potential, G] <;>
    linarith only [h3, h4, h5, h6, h10]

private theorem sum_minorant (p : PotentialId) (X : Config 5) :
    (coeff p).1 * energy (G 2) X - (coeff p).2 * energy (G 1) X ≤ energy p.potential X := by
  unfold energy
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases hij : i < j
  · simp only [ite_eq_left hij, G, pow_one]
    simpa only [sub_sub_cancel] using minorant p (sub_nonneg.mpr (chordSq_le_four (X i) (X j)))
  · simp [hij]

/-- A coordinate hemisphere gives these two moment bounds with the same v. -/
theorem energy_gt_of_bounds (p : PotentialId) (X : Config 5) {v : ℝ}
    (h1 : 15 + v^2 ≤ energy (G 1) X)
    (h2 : 10 + 4 * (energy (G 1) X - 15) + 2 * (v^2 + (5-v)^2/2) ≤ energy (G 2) X) :
    energy p.potential tbp < energy p.potential X := by
  have h := sum_minorant p X
  have hs := sq_nonneg (v - 5 * (coeff p).1 / (7 * (coeff p).1 - (coeff p).2 : ℝ))
  cases p <;> norm_num [coeff, PotentialId.tbpEnergy_eq] at h hs ⊢ <;>
    linarith only [h1, h2, h, hs]

/-- All six auxiliary potentials exceed their TBP energy on a closed coordinate hemisphere. -/
theorem energy_gt (p : PotentialId) (X : Config 5) (k : Fin 3)
    (hk : ∀ i, 0 ≤ (X i : E3) k) : energy p.potential tbp < energy p.potential X := by
  obtain ⟨_, h1, h2⟩ := HemisphereMoment.bounds X k hk
  exact energy_gt_of_bounds p X h1 h2

end FivePointEnergy.Tasks.G6.HemisphereEnergy
