module

public import FivePointEnergy.Tasks.G1.Task_G1_4.Energy
public import FivePointEnergy.Tasks.G1.Task_G1_3
public import FivePointEnergy.Tasks.G1.Task_G1_7
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import FivePointEnergy.Tasks.G1.Task_G1_2
import FivePointEnergy.Tasks.G1.Task_G1_10

/-! # G1-4: the three positive-exponent interpolation statements

G1-1, G1-3, and G1-7 supply matching and the pointwise lower bounds.
The remaining explicit inputs are G1-2's positive coefficients and G1-10's
quadratic minimum. The conclusion is the unchanged public `G1_4` statement.

Richard Evan Schwartz, Divide and Conquer: A Distributed Approach to Five Point
Energy Minimization, arXiv:2301.05090v4 (2026), §§3.1, 4.1–4.2.
-/

@[expose] public section

noncomputable section

namespace FivePointEnergy.Tasks.G1.Task_G1_4

open FivePointEnergy.Contracts FivePointEnergy.TaskStatements.G1

/-- The middle-case root theorem gives its pointwise lower bound through exponent 16. -/
theorem middle_lower (s : ℝ) (hs : s ∈ Set.Icc (6 : ℝ) 16) :
    PointwiseLower s (interpolant .middle s) := by
  obtain ⟨_, _, _, _, _, hroots⟩ := Task_G1_7.proof s hs
  exact Task_G1_3.proof.lowerOfRoots s _ (by linarith [hs.1])
    (Task_G1_1.proof.matching .middle s) hroots

/-- All three registered cases have a lower bound on the complete chord interval `(0,2]`. -/
theorem pointwise_lower (c : Case) (s : ℝ) (hs : s ∈ c.interval) :
    PointwiseLower s (interpolant c s) := by
  cases c with
  | low => exact (Task_G1_3.proof.caseOne s hs).2
  | middle => exact middle_lower s ⟨hs.1, hs.2.trans (by norm_num)⟩
  | high =>
    rw [← Task_G1_1.proof.sameCases s]
    exact middle_lower s ⟨by linarith [hs.1], hs.2.trans (by norm_num [sPlus])⟩

/-- Every exponent in a registered case is strictly positive. -/
theorem exponent_pos (c : Case) (s : ℝ) (hs : s ∈ c.interval) : 0 < s := by
  cases c <;> simp only [Case.interval, Set.mem_Ioc, Set.mem_Icc] at hs <;> linarith [hs.1]

/-- The same energy comparison applies to each actual potential pair and its interval. -/
theorem case_interpolates (hP : G1_2) (hT : G1_10) (c : Case) :
    Interpolates (Energy.leftPotential c) (Energy.rightPotential c) c.interval := by
  intro s hs C hC hA hB
  exact Energy.compare c s (exponent_pos c s hs) (hP.positive c s hs)
    (pointwise_lower c s hs) hT C hC hA hB

/-- G1-4: all three full interpolation intervals from the two explicit upstream inputs. -/
theorem proof (hP : G1_2) (hT : G1_10) : G1_4 :=
  ⟨case_interpolates hP hT .low, case_interpolates hP hT .middle,
    case_interpolates hP hT .high⟩

/-- Interpolation on the three positive-exponent intervals. -/
theorem closedProof : G1_4 :=
  proof Task_G1_2.proof Task_G1_10.proof

end FivePointEnergy.Tasks.G1.Task_G1_4
