module

public import FivePointEnergy.TaskStatements.G1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Negative-exponent registration in the basis 1, t, t², t³, t⁵.
The five rows of the fixed inverse matrix give the three values and two
scaled derivatives with the negative sign required by the signed potential.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Polynomial

namespace FivePointEnergy.Tasks.G1.Task_G1_N.Matching

open FivePointEnergy.TaskStatements.G1

/-- All five registration equations hold for every real exponent. -/
theorem matching (s : ℝ) :
    FivePointEnergy.TaskStatements.G1.Matching (-1) s (negativeInterpolant s) := by
  intro i
  fin_cases i <;>
    simp [matchingValue, negativeInterpolant, negativeCoeff, negativeRows, rhs,
      Fin.sum_univ_five] <;> ring

end FivePointEnergy.Tasks.G1.Task_G1_N.Matching
