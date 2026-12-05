module

public import FivePointEnergy.Tasks.G2.Task_G2_3.Aggregate
public import FivePointEnergy.Tasks.G2.Task_G2_3.Bounds
public import FivePointEnergy.Tasks.G2.Task_G2_3.FormalBases
public import FivePointEnergy.Tasks.G2.Task_G2_3.JetData
public import FivePointEnergy.Tasks.G2.Task_G2_3.TaylorDerivative
import Mathlib.Data.Rat.BigOperators

/-! Connect the cached formal Taylor coefficients to exact centre derivatives. -/

@[expose] public section

open scoped BigOperators
open MvPowerSeries

namespace FivePointEnergy.Tasks.G2.Task_G2_3

open FivePointEnergy.TaskStatements.G2
open Task_G2_6.Energy Task_G2_6.SlackWeights

def taylorFrom (data : JetArray) (word : List (Fin 4)) : Quad :=
  scalar ((∏ i : Fin 4, (word.count i).factorial : ℕ) : ℚ) *
    readJet data (fun i => word.count i)

private theorem real_taylorFrom {data : JetArray} {F : TaylorSeries}
    (hf : Realizes 6 (readJet data) F) (word : List (Fin 4)) (hw : word.length ≤ 6) :
    realValue (taylorFrom data word) =
      (∏ i : Fin 4, (word.count i).factorial : ℝ) *
        coeff (Finsupp.equivFunOnFinite.symm (fun i => word.count i)) F := by
  have hdegree : totalDegree (fun i => word.count i) = word.length := by
    simpa only [totalDegree, Fin.sum_univ_four] using (sum_count_eq_length word)
  simp only [taylorFrom, map_mul, realValue_scalar, Rat.cast_prod, Rat.cast_natCast, Nat.cast_prod]
  rw [hf _ (hdegree.trans_le hw), fIndex]

def taylorNorthQ (k : ℕ) (i : Fin 4) {m : ℕ} (I : Fin m → Fin 2) : Quad :=
  if k ∈ usedExponents ∧ k ≠ 3 ∧ m ≤ 6 then
    taylorFrom (northPowerData i k) (List.ofFn fun j => Fin.castLE (by decide) (I j))
  else centerNorthQ k i I

def taylorPairQ (k : ℕ) (i j : Fin 4) {m : ℕ} (I : Fin m → Fin 4) : Quad :=
  if i < j ∧ k ∈ usedExponents ∧ k ≠ 3 ∧ m ≤ 6 then
    taylorFrom (pairPowerData i j k) (List.ofFn I)
  else centerPairQ k i j I

private theorem taylorNorthQ_eq_of_realizes
    (realizesNorthPower : ∀ (i : Fin 4) (k : ℕ), k ∈ usedExponents → k ≠ 3 →
      Realizes 6 (readJet (northPowerData i k)) (formalNorthBase (selMap (northSel4 i) tbpCenter) ^ k))
    (k : ℕ) (i : Fin 4) {m : ℕ} (I : Fin m → Fin 2) : taylorNorthQ k i I = centerNorthQ k i I := by
  unfold taylorNorthQ
  split_ifs with h
  · apply realValue_injective
    rw [real_taylorFrom (realizesNorthPower i k h.1 h.2.1) _ (by simpa using h.2.2),
      centerNorthQ, real_evalWordQ _ (selectedCenter_square _), selectedCenter_real,
      evalTerms_derive_eq_coeff, formalEvalTerms_northPow]
  · rfl

private theorem taylorPairQ_eq_of_realizes
    (realizesPairPower : ∀ (i j : Fin 4), i < j → ∀ k : ℕ, k ∈ usedExponents → k ≠ 3 →
      Realizes 6 (readJet (pairPowerData i j k)) (formalPairBase (selMap (pairSel i j) tbpCenter) ^ k))
    (k : ℕ) (i j : Fin 4) {m : ℕ} (I : Fin m → Fin 4) : taylorPairQ k i j I = centerPairQ k i j I := by
  unfold taylorPairQ
  split_ifs with h
  · apply realValue_injective
    rw [real_taylorFrom (realizesPairPower i j h.1 k h.2.1 h.2.2.1) _ (by simpa using h.2.2.2),
      centerPairQ, real_evalWordQ _ (selectedCenter_square _), selectedCenter_real,
      evalTerms_derive_eq_coeff, formalEvalTerms_pairPow]
  · rfl

/-- The centre energy derivative from the degree-six table, with exact fallback outside its
certified domain. -/
def taylorEnergyQ (a : LocalPotential) {m : ℕ} (I : Fin m → Fin 7) : Quad :=
  ∑ k ∈ usedExponents, if coeffQ a k = 0 then 0 else scalar (coeffQ a k) *
    ((∑ i : Fin 4, match projectWord (northSel i) I with
        | none => 0
        | some J => taylorNorthQ k i J) +
      ∑ i : Fin 4, ∑ j : Fin 4, if i < j then (match projectWord (pairSel i j) I with
        | none => 0
        | some J => taylorPairQ k i j J) else 0)

/-- Accurate north-pole and pair tables suffice to certify the energy evaluator. -/
theorem taylorEnergyQ_eq_of_realizes
    (realizesNorthPower : ∀ (i : Fin 4) (k : ℕ), k ∈ usedExponents → k ≠ 3 →
      Realizes 6 (readJet (northPowerData i k)) (formalNorthBase (selMap (northSel4 i) tbpCenter) ^ k))
    (realizesPairPower : ∀ (i j : Fin 4), i < j → ∀ k : ℕ, k ∈ usedExponents → k ≠ 3 →
      Realizes 6 (readJet (pairPowerData i j k)) (formalPairBase (selMap (pairSel i j) tbpCenter) ^ k))
    (a : LocalPotential) {m : ℕ} (I : Fin m → Fin 7) : taylorEnergyQ a I = centerEnergyQ a I := by
  rw [taylorEnergyQ, centerEnergyQ]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · rfl
  · simp only [northContributionQ, pairContributionQ]
    congr 2
    · refine Finset.sum_congr rfl fun i _ => ?_
      cases projectWord (northSel i) I <;> simp [taylorNorthQ_eq_of_realizes realizesNorthPower]
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · cases projectWord (pairSel i j) I <;> simp [taylorPairQ_eq_of_realizes realizesPairPower]
      · rfl

end FivePointEnergy.Tasks.G2.Task_G2_3
