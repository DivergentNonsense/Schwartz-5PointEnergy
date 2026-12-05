module

public import FivePointEnergy.Tasks.G2.Task_G2_3.Exact
public import FivePointEnergy.Tasks.G2.Task_G2_3.Reduction
import Mathlib.Tactic.NormNum

/-! Sum the centre derivatives in the exact coefficient field and transfer the numerical
checks on the sorted words to the full G2-3 statement. -/

@[expose] public section

open scoped BigOperators

namespace FivePointEnergy.Tasks.G2.Task_G2_3

open FivePointEnergy.TaskStatements.G2
open FivePointEnergy.Tasks.G2.Task_G2_6.Energy

/-- The coefficients of the local potentials in their scalar base variable. -/
def coeffQ : LocalPotential → ℕ → ℚ
  | .g4, k => if k = 4 then 1 else 0
  | .g5Flat, k => if k = 5 then 1 else if k = 1 then -25 else 0
  | .g6, k => if k = 6 then 1 else 0
  | .scaledG10Sharp, k =>
    if k = 10 then 1 / 32 else if k = 5 then 13 / 32 else if k = 2 then 68 / 32 else 0

theorem coeffQ_real (a : LocalPotential) (k : ℕ) : (coeffQ a k : ℝ) = coeff a k := by
  cases a <;> simp only [coeffQ, coeff] <;> split_ifs <;> norm_num

def northContributionQ {m : ℕ} (k : ℕ) (i : Fin 4) (I : Fin m → Fin 7) : Quad :=
  match projectWord (northSel i) I with
  | none => 0
  | some J => centerNorthQ k i J

def pairContributionQ {m : ℕ} (k : ℕ) (i j : Fin 4) (I : Fin m → Fin 7) : Quad :=
  if i < j then
    match projectWord (pairSel i j) I with
    | none => 0
    | some J => centerPairQ k i j J
  else 0

/-- The complete local energy derivative evaluated in `ℚ(√3)`. Zero coefficients avoid
expanding any of the corresponding base powers. -/
def centerEnergyQ (a : LocalPotential) {m : ℕ} (I : Fin m → Fin 7) : Quad :=
  ∑ k ∈ usedExponents, if coeffQ a k = 0 then 0 else scalar (coeffQ a k) *
    ((∑ i : Fin 4, northContributionQ k i I) + ∑ i : Fin 4, ∑ j : Fin 4, pairContributionQ k i j I)

private theorem real_northContributionQ {m : ℕ} (k : ℕ) (i : Fin 4) (I : Fin m → Fin 7) :
    realValue (northContributionQ k i I) =
      match projectWord (northSel i) I with
      | none => 0
      | some J => mixedPartial J (northPower k) (selMap (northSel i) tbpCenter) := by
  cases h : projectWord (northSel i) I <;> simp [northContributionQ, h, real_centerNorthQ]

private theorem real_pairContributionQ {m : ℕ} (k : ℕ) (i j : Fin 4) (I : Fin m → Fin 7) :
    realValue (pairContributionQ k i j I) =
      if i < j then (match projectWord (pairSel i j) I with
        | none => 0
        | some J => mixedPartial J (pairPower k) (selMap (pairSel i j) tbpCenter)) else 0 := by
  by_cases hlt : i < j
  · cases h : projectWord (pairSel i j) I <;> simp [pairContributionQ, hlt, h, real_centerPairQ]
  · simp [pairContributionQ, hlt]

/-- The exact evaluator computes the specified analytic derivative at `tbpCenter`. -/
theorem real_centerEnergyQ (a : LocalPotential) {m : ℕ} (I : Fin m → Fin 7) :
    realValue (centerEnergyQ a I) = mixedPartial I (localEnergy a) tbpCenter := by
  rw [centerEnergyQ, map_sum, mixedPartial_localEnergy]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hz : coeffQ a k = 0
  · simp [hz, ← coeffQ_real a k]
  · simp only [hz, ite_false, map_mul, realValue_scalar, coeffQ_real, map_add,
      map_sum, real_northContributionQ, real_pairContributionQ]
    congr 1

/-- For each derivative order, it suffices to check the finitely enumerated sorted words. -/
theorem proof_of_checks
    (third : ∀ a (I : Fin 3 → Fin 7), I ∈ wordsGE 7 3 0 →
      |realValue (centerEnergyQ a I)| < 45893)
    (higher : ∀ a (j : Fin 3) (I : Fin (j.val + 4) → Fin 7), I ∈ wordsGE 7 (j.val + 4) 0 →
      taylorScale ^ (j.val + 1) * |realValue (centerEnergyQ a I)| / ((j.val + 1).factorial : ℝ) < 75) :
    G2_3 := by
  constructor
  · intro a I
    obtain ⟨J, hJ, heq⟩ := mixedPartial_sorted (Task_G2_1.proof.smooth a) I tbpCenter
    rw [heq, ← real_centerEnergyQ]
    exact third a J (mem_wordsGE hJ fun _ => Nat.zero_le _)
  · intro a j I
    obtain ⟨J, hJ, heq⟩ := mixedPartial_sorted (Task_G2_1.proof.smooth a) I tbpCenter
    rw [heq, ← real_centerEnergyQ]
    exact higher a j J (mem_wordsGE hJ fun _ => Nat.zero_le _)

end FivePointEnergy.Tasks.G2.Task_G2_3
