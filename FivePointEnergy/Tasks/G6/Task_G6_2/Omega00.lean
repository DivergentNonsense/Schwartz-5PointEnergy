module

public import FivePointEnergy.TaskStatements.G6
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The C1 region leaf (Schwartz v4, §10.2)
The rational box is contained in the local cube about the triangular bipyramid.
The only irrational center coordinate is bounded by exact squared comparisons.
-/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Task_G6_2.Omega00

open FivePointEnergy.G6
open FivePointEnergy.TaskStatements.G6

private theorem sqrtThird_bounds :
    (619925131 : ℝ) / 2 ^ (30 : ℕ) ≤ Real.sqrt 3 / 3 ∧
      Real.sqrt 3 / 3 ≤ (619925132 : ℝ) / 2 ^ (30 : ℕ) := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hs' : (Real.sqrt 3 / 3) ^ 2 = (1 : ℝ) / 3 := by
    rw [div_pow, hs]
    norm_num
  constructor
  · apply le_of_sq_le_sq _ (div_nonneg (Real.sqrt_nonneg _) (by norm_num))
    rw [hs']
    norm_num
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [hs']
    norm_num

/-- C1: each point of a box contained in `omega00` belongs to the local cube. -/
theorem omega00_sound (b : Block) (x : Configuration)
    (hb : boxWithin b omega00) (hx : Contains b x) :
    parametersOf x ∈ omega0 := by
  have h : Contains omega00 x := fun i => subrect_sound (hb i) (hx i)
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  norm_num [Rect.Contains, omega00, rect] at h0 h1 h2 h3
  -- The first rectangle has a degenerate y interval; that coordinate is omitted in q.
  have hy0 : (x 0).2 = 0 := le_antisymm h0.2.2.2 h0.2.2.1
  let q : Coordinates := WithLp.toLp 2
    ![(x 0).1, (x 1).1, (x 1).2, (x 2).1, (x 2).2, (x 3).1, (x 3).2]
  refine ⟨q, ?_, ?_⟩
  · change ∀ i, |q i - tbpCenter i| ≤ (1 : ℝ) / 2 ^ (17 : ℕ)
    intro i
    rcases sqrtThird_bounds with ⟨hslo, hshi⟩
    fin_cases i <;> simp [q, tbpCenter, abs_le] <;> constructor
    all_goals first
      | linarith only [h0.1, h0.2.1]
      | linarith only [h1.1, h1.2.1]
      | linarith only [h1.2.2.1, h1.2.2.2, hslo, hshi]
      | linarith only [h2.1, h2.2.1]
      | linarith only [h2.2.2.1, h2.2.2.2]
      | linarith only [h3.1, h3.2.1]
      | linarith only [h3.2.2.1, h3.2.2.2, hslo, hshi]
  · funext i
    fin_cases i <;> simp [fromCoordinates, q, parametersOf, hy0]

end FivePointEnergy.Tasks.G6.Task_G6_2.Omega00
