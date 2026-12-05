module

public import FivePointEnergy.Tasks.G1.Task_G1_7.Data
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The certified positive difference of derivatives and the two endpoint signs. -/

public section

open Polynomial

namespace FivePointEnergy.Tasks.G1.Task_G1_7.Certificate

open FivePointEnergy.TaskStatements.G1

private theorem gamma_positive (s : ℝ) (hs : s ∈ Set.Icc (6 : ℝ) 16)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 4) :
    0 < ((beta s).derivative.derivative - (beta s).derivative).eval t := by
  have rows (k : Fin 16) (j : Fin 8) : 0 < (prefixRow k j).eval s :=
    rows_positive hs (prefix_mem k j)
  by_cases he : t = 4
  · have h := gamma_cell_positive (s := s) (w := 1) 15 (by norm_num) (rows 15)
    rw [he]
    norm_num at h ⊢
    exact h
  · have h4 : 4 * t < (16 : ℝ) := by linarith [lt_of_le_of_ne ht.2 he]
    have hz : 0 ≤ 4 * t := by linarith [ht.1]
    have hk : ⌊4 * t⌋₊ < 16 := (Nat.floor_lt hz).mpr h4
    let k : Fin 16 := ⟨⌊4 * t⌋₊, hk⟩
    let w : ℝ := 4 * t - (k : ℝ)
    have w_mem : w ∈ Set.Icc (0 : ℝ) 1 := by
      have hlo := Nat.floor_le hz
      have hhi := Nat.lt_floor_add_one (4 * t)
      change 0 ≤ 4 * t - (⌊4 * t⌋₊ : ℝ) ∧ 4 * t - (⌊4 * t⌋₊ : ℝ) ≤ 1
      exact ⟨by linarith, by linarith⟩
    have harg : ((k : ℝ) + w) / 4 = t := by unfold w; ring
    simpa only [harg] using gamma_cell_positive k w_mem (rows k)

/-- The numerical part of Lemma 4.6 for the common interpolant of Cases 2 and 3. -/
theorem proof (s : ℝ) (hs : s ∈ Set.Icc (6 : ℝ) 16) : ∃ b : Polynomial ℝ,
    psi s (interpolant .middle s) = (X - 1) * (X - 2) * b ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 4, 0 < (b.derivative.derivative - b.derivative).eval t) ∧
    b.derivative.eval 0 < 0 ∧ 0 < b.derivative.eval 4 := by
  refine ⟨beta s, factor s, gamma_positive s hs, ?_, ?_⟩
  · have h := mul_pos (scale_pos s) (rows_positive hs left_mem)
    rw [← left_eq] at h
    linarith
  · rw [right_eq]
    exact mul_pos (scale_pos s) (rows_positive hs right_mem)

end FivePointEnergy.Tasks.G1.Task_G1_7.Certificate
