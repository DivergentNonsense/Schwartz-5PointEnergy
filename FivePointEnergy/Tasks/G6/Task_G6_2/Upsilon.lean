module

public import FivePointEnergy.TaskStatements.G6
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The competing-region leaves C3♯ and C3♯♯ (Schwartz v4, §10.2, Ingredient 3)
Both rules compare a box with the starred rectangle product `G6.upsilon`, whose third
height interval is `[-24, 24] / 512`. On `Ω` the starred product cuts out exactly `Υ`
(erratum S26-010), which gives the inclusion rule. The product contains `Υ`, so a box with
one coordinate interval strictly separated from it misses `Υ`.
-/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Task_G6_2.Upsilon

open FivePointEnergy.G6
open FivePointEnergy.TaskStatements.G6

private theorem parametersOf_fst (x : Configuration) (i : Fin 4) :
    parametersOf x i 0 = (x i).1 := rfl

private theorem parametersOf_snd (x : Configuration) (i : Fin 4) :
    parametersOf x i 1 = (x i).2 := rfl

/-- Every point of `Υ` lies in the starred rectangle product. -/
theorem contains_of_mem_upsilon (x : Configuration)
    (hx : parametersOf x ∈ FivePointEnergy.upsilon) :
    Contains FivePointEnergy.G6.upsilon x := by
  simp only [FivePointEnergy.upsilon, Set.mem_ofPred_eq, parametersOf_fst,
    parametersOf_snd] at hx
  rcases hx with ⟨_, hx0l, hx0u, hy0, hx1l, hx1u, hy1l, hy1u,
    hx2l, hx2u, hy2l, hy2u, hx3l, hx3u, hy3l, hy3u⟩
  intro i
  fin_cases i <;> simp only [Rect.Contains] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [FivePointEnergy.G6.upsilon, rect] <;> linarith

/-- C3♯: on `Ω`, a box inside the starred rectangle product lies in `Υ`. -/
theorem upsilonInclusion_sound (b : Block) (x : Configuration)
    (hb : inUpsilon b = true) (hx : Contains b x) (hω : parametersOf x ∈ omega) :
    parametersOf x ∈ FivePointEnergy.upsilon := by
  have h := special_sound hb hx
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  norm_num [Rect.Contains, FivePointEnergy.G6.upsilon, rect] at h0 h1 h2 h3
  have hy0 : (x 0).2 = 0 := le_antisymm h0.2.2.2 h0.2.2.1
  have hbox : parametersOf x ∈ upsilonStarBox := by
    simp only [upsilonStarBox, Set.mem_ofPred_eq, parametersOf_fst, parametersOf_snd]
    refine ⟨?_, ?_, hy0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  rw [← upsilonStarBox_inter_omega]
  exact ⟨hbox, hω⟩

/-- C3♯♯: a box with one coordinate interval strictly separated from the starred rectangle
product contains no point of `Υ`. -/
theorem upsilonExclusion_sound (b : Block) (x : Configuration)
    (hb : outsideSpecialBox b) (hx : Contains b x) :
    parametersOf x ∉ FivePointEnergy.upsilon := by
  intro hu
  obtain ⟨j, hj⟩ := hb
  obtain ⟨hxl, hxu, hyl, hyu⟩ := hx j
  obtain ⟨hsxl, hsxu, hsyl, hsyu⟩ := contains_of_mem_upsilon x hu j
  rcases hj with h | h | h | h
  · have h' : ((b j).xhi : ℝ) < ((FivePointEnergy.G6.upsilon j).xlo : ℝ) := by
      exact_mod_cast h
    linarith
  · have h' : ((FivePointEnergy.G6.upsilon j).xhi : ℝ) < ((b j).xlo : ℝ) := by
      exact_mod_cast h
    linarith
  · have h' : ((b j).yhi : ℝ) < ((FivePointEnergy.G6.upsilon j).ylo : ℝ) := by
      exact_mod_cast h
    linarith
  · have h' : ((FivePointEnergy.G6.upsilon j).yhi : ℝ) < ((b j).ylo : ℝ) := by
      exact_mod_cast h
    linarith

end FivePointEnergy.Tasks.G6.Task_G6_2.Upsilon
