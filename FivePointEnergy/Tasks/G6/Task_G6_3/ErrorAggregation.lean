module

public import FivePointEnergy.TaskStatements.G6
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

namespace FivePointEnergy.Tasks.G6.Task_G6_3.ErrorAggregation

open scoped BigOperators
open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

/-- The uninflated base bound used by the production reference for its table of corners. -/
@[expose] def tableHigh (b : Block) (i j : Fin 5) : ℚ :=
  ((points b i).map fun v => (points b j).map (pairBase v)).flatten.foldl max 0

/-- A reverse direction reuses the forward corner maximum; the north pole is never moved. -/
def directedReference (p : PotentialId) (b : Block) (i j : Fin 5) : ℚ :=
  if i = 4 ∨ i = j then 0
  else referenceLocalError p (positiveTerms p) (measures b i) (measures b j) (j == 4)
    (if i < j then tableHigh b i j else tableHigh b j i)

private def exponents : Finset ℕ := (Finset.range (10 + 1)).filter (fun k => 2 ≤ k)

private noncomputable def polynomialError (k : ℕ) (D δ u : ℝ) : ℝ :=
  (k : ℝ) * (k - 1 : ℕ) / 2 * u ^ (k - 2) * D + 2 * k * u ^ (k - 1) * δ

/-- The exact weighted real polynomial corresponding to one checked direction. -/
private theorem referenceLocalError_cast (p : PotentialId) (di dj : ℚ × ℚ)
    (northLast : Bool) (high : ℚ) :
    let u : ℝ := if northLast then high else high + 2 * ((di.2 : ℝ) + dj.2 + di.2 * dj.2)
    (referenceLocalError p (positiveTerms p) di dj northLast high : ℝ) =
      (p.coeff 1 : ℝ) * (2 * di.2) +
        ∑ k ∈ exponents, (p.coeff k : ℝ) * polynomialError k di.1 di.2 u := by
  have h3 : positiveTerms .g3 = [(3,1)] := by decide
  have h4 : positiveTerms .g4 = [(4,1)] := by decide
  have h5 : positiveTerms .g5Flat = [(5,1)] := by decide
  have h6 : positiveTerms .g6 = [(6,1)] := by decide
  have h10a : positiveTerms .g10Sharp = [(2,68),(5,13),(10,1)] := by decide
  have h10b : positiveTerms .g10SharpSharp = [(2,102),(5,28),(10,1)] := by decide
  cases p <;> cases northLast <;>
    norm_num [referenceLocalError, h3, h4, h5, h6, h10a, h10b, PotentialId.coeff,
      exponents, polynomialError, Finset.sum_filter, Finset.sum_range_succ] <;> ring

private theorem dir_sum_eq (b : Block) (p : PotentialId) :
    (referenceLeafData p b).2 = ∑ i : Fin 5, ∑ j : Fin 5, directedReference p b i j := by
  let err (i j : Fin 5) (last : Bool) (u : ℚ) :=
    referenceLocalError p (positiveTerms p) (measures b i) (measures b j) last u
  change (pairs.map fun (i,j) => err i j (j == 4) (tableHigh b i j) +
    if j = 4 then 0 else err j i false (tableHigh b i j)).sum = _
  simp only [pairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.sum_univ_succ, directedReference]
  norm_num [Fin.lt_def, err]
  abel

private noncomputable def realDirected (B : Contracts.Block) (p : PotentialId)
    (i j : Fin 5) : ℝ :=
  (p.coeff 1 : ℝ) * B.directedError 1 i j +
    ∑ k ∈ exponents, (p.coeff k : ℝ) * B.directedError k i j

private theorem realDirected_sum (B : Contracts.Block) (p : PotentialId) :
    (∑ i : Fin 5, ∑ j : Fin 5, realDirected B p i j) = B.energyError 10 p.coeff := by
  unfold Contracts.Block.energyError
  change _ = (p.coeff 1 : ℝ) * (∑ i, ∑ j, B.directedError 1 i j) +
    ∑ k ∈ exponents, (p.coeff k : ℝ) * (∑ i, ∑ j, B.directedError k i j)
  simp only [realDirected, Finset.sum_add_distrib]
  congr 1
  · simp only [Finset.mul_sum]
  · calc
      _ = ∑ i : Fin 5, ∑ k ∈ exponents, ∑ j : Fin 5,
          (p.coeff k : ℝ) * B.directedError k i j := by
            apply Finset.sum_congr rfl
            intro i _
            exact Finset.sum_comm
      _ = ∑ k ∈ exponents, ∑ i : Fin 5, ∑ j : Fin 5,
          (p.coeff k : ℝ) * B.directedError k i j := Finset.sum_comm
      _ = _ := by simp only [Finset.mul_sum]

private theorem polynomialError_mono (k : ℕ) {D δ low high : ℝ}
    (hD : 0 ≤ D) (hδ : 0 ≤ δ) (hlo : 0 ≤ low) (hhi : low ≤ high) :
    polynomialError k D δ low ≤ polynomialError k D δ high := by
  unfold polynomialError
  gcongr

/-- Once the corner-derived diameter, displacement, and base bounds are known, the
production reference's rational error covers the real contract's total error. The only
geometric hypotheses are stated explicitly; the coefficient and pair accounting is exact. -/
theorem energyError_le_reference (p : PotentialId) (b : Block)
    (hD : ∀ i : Fin 5, ((measures b i).1 : ℝ) = (contractBlock b).diameterSq i)
    (hδ : ∀ i : Fin 5, ((measures b i).2 : ℝ) = (contractBlock b).delta i)
    (hDn : ∀ i : Fin 5, 0 ≤ ((measures b i).1 : ℝ))
    (hδn : ∀ i : Fin 5, 0 ≤ ((measures b i).2 : ℝ))
    (hBase : ∀ i j : Fin 5, i ≠ 4 → i ≠ j →
      let high : ℝ := if i < j then tableHigh b i j else tableHigh b j i
      0 ≤ 2 + 2 * (contractBlock b).dotBound i j ∧
        2 + 2 * (contractBlock b).dotBound i j ≤
          if j = 4 then high else
            high + 2 * (((measures b i).2 : ℝ) + (measures b j).2 +
              (measures b i).2 * (measures b j).2)) :
    (contractBlock b).energyError 10 p.coeff ≤ ((referenceLeafData p b).2 : ℝ) := by
  rw [← realDirected_sum, dir_sum_eq]
  simp only [Rat.cast_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases hzero : i = 4 ∨ i = j
  · simp [directedReference, realDirected, Contracts.Block.directedError, hzero]
  · have hn : ¬ (i = Fin.last 4 ∨ i = j) := hzero
    have hi : i ≠ 4 := fun e => hzero (Or.inl e)
    have hij : i ≠ j := fun e => hzero (Or.inr e)
    have hb := hBase i j hi hij
    simp only [directedReference, ite_eq_right hzero, referenceLocalError_cast]
    unfold realDirected
    simp only [Contracts.Block.directedError, ite_eq_right hn, ite_true]
    rw [← hδ i, ← hD i]
    apply add_le_add (le_refl _)
    apply Finset.sum_le_sum
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
    simp only [ite_eq_right (show k ≠ 1 by omega)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply polynomialError_mono k (hDn i) (hδn i) hb.1
    simpa only [beq_iff_eq, apply_ite] using hb.2

end FivePointEnergy.Tasks.G6.Task_G6_3.ErrorAggregation
