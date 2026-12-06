module

public import FivePointEnergy.Tasks.G1.Task_G1_N.Bernstein
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Twelve rational Taylor–Bernstein checks for the six G1-N sign conditions. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G1.Task_G1_N

open Bernstein

private def logs (b : ℚ) : Ball :=
  if b = 2 then Ball.segment (693147180 / 10^9) (693147181 / 10^9)
  else if b = 3 then Ball.segment (1098612288 / 10^9) (1098612289 / 10^9)
  else Ball.segment (1386294361 / 10^9) (1386294362 / 10^9)

private theorem log_segment {b l h : ℚ} (hc : logCheck b 30 l h = true) :
    (Ball.segment l h).Holds (Real.log b) :=
  Ball.segment_mem (logCheck_sound hc).1 (logCheck_sound hc).2

private theorem valid_log {b : ℚ} (h : b = 2 ∨ b = 3 ∨ b = 4) :
    1 ≤ b ∧ (logs b).Holds (Real.log b) := by
  rcases h with rfl | rfl | rfl <;> refine ⟨by decide, ?_⟩
  all_goals exact log_segment (by decide +kernel)

/-- Combine equal bases before bounding their derivatives. -/
private def deltaRows : List Term := [⟨4, -68 / 3, 2⟩, ⟨2, 52 / 3, 8 / 3⟩, ⟨3, 16 / 3, 80 / 9⟩]
private def originRows : List Term := [⟨4, 15, 0⟩, ⟨2, -102, -24⟩, ⟨3, 88, -24⟩]

private theorem delta_rows (u : ℝ) : claim deltaTerms u = claim deltaRows u := by
  simp [claim, Term.eval, deltaTerms, deltaRows]; ring

private theorem origin_rows (u : ℝ) : claim originTerms u = claim originRows u := by
  simp [claim, Term.eval, originTerms, originRows]; ring

private def supported (ts : List Term) : Bool :=
  ts.all fun T => decide (T.base = 2 ∨ T.base = 3 ∨ T.base = 4)

private theorem certify (ts : List Term) (degree : ℕ) (hb : supported ts = true)
    (left : check logs ts false degree = true) (right : check logs ts true degree = true) :
    ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < claim ts u := by
  apply positive _ left right
  intro T hT
  exact valid_log (of_decide_eq_true (List.all_eq_true.mp hb T hT))

theorem delta_positive (u : ℝ) (hu : u ∈ Set.Ioo 0 1) : 0 < claim deltaTerms u := by
  rw [delta_rows]
  exact certify deltaRows 8 (by decide) (by decide +kernel) (by decide +kernel) u hu

theorem coeff_positive : ∀ i : Fin 4, ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < claim (coeffTerms i) u := by
  intro i
  fin_cases i
  · exact certify coeffTerm1 4 (by decide) (by decide +kernel) (by decide +kernel)
  · exact certify coeffTerm2 6 (by decide) (by decide +kernel) (by decide +kernel)
  · exact certify coeffTerm3 6 (by decide) (by decide +kernel) (by decide +kernel)
  · exact certify coeffTerm4 6 (by decide) (by decide +kernel) (by decide +kernel)

theorem origin_positive (u : ℝ) (hu : u ∈ Set.Ioo 0 1) : 0 < claim originTerms u := by
  rw [origin_rows]
  exact certify originRows 5 (by decide) (by decide +kernel) (by decide +kernel) u hu

end FivePointEnergy.Tasks.G1.Task_G1_N
