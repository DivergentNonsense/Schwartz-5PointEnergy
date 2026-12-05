module

public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

/-! A coefficient identity for iterated formal derivatives of a multivariate power series. -/

@[expose] public section

open scoped BigOperators

namespace FivePointEnergy.Tasks.G2.Task_G2_3

open MvPowerSeries

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R]

private noncomputable def countIndex (word : List σ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => word.count i)

private theorem countIndex_cons (i : σ) (word : List σ) :
    countIndex (i :: word) = countIndex word + Finsupp.single i 1 := by
  ext j
  by_cases h : j = i
  · subst j
    simp [countIndex]
  · simp [countIndex, h, Ne.symm h]

private theorem risingProduct_cons (n : σ →₀ ℕ) (i : σ) (word : List σ) :
    (∏ j : σ, ((n j + 1).ascFactorial ((i :: word).count j) : R)) =
      (∏ j : σ, ((n j + 1).ascFactorial (word.count j) : R)) *
        ((n + countIndex word) i + 1 : R) := by
  calc
    _ = ∏ j : σ, ((n j + 1).ascFactorial (word.count j) : R) *
        (if j = i then ((n + countIndex word) i + 1 : R) else 1) := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases h : j = i
      · subst j
        simp only [List.count_cons_self, Nat.ascFactorial_succ, Nat.cast_mul, Nat.cast_add,
          Nat.cast_one, Finsupp.add_apply, countIndex]
        simp
        ring
      · simp [h, Ne.symm h]
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      simp

private theorem coeff_foldl_pderiv (f : MvPowerSeries σ R) (word : List σ) (n : σ →₀ ℕ) :
    coeff n (word.foldl (fun g i => MvPowerSeries.pderiv i g) f) =
      (∏ j : σ, ((n j + 1).ascFactorial (word.count j) : R)) * coeff (n + countIndex word) f := by
  induction word generalizing f with
  | nil =>
    have h : countIndex ([] : List σ) = 0 := by
      ext i
      simp [countIndex]
    simp [h]
  | cons i word ih =>
    rw [List.foldl_cons, ih, coeff_pderiv, risingProduct_cons, countIndex_cons, add_assoc]
    ring

/-- Each coordinate contributes the factorial of its multiplicity in the differentiation word. -/
theorem coeff_zero_foldl_pderiv (f : MvPowerSeries σ R) (word : List σ) :
    coeff 0 (word.foldl (fun g i => MvPowerSeries.pderiv i g) f) =
      (∏ i : σ, (word.count i).factorial : R) *
        coeff (Finsupp.equivFunOnFinite.symm (fun i => word.count i)) f := by
  rw [coeff_foldl_pderiv]
  simp [countIndex]

/-- The total degree of the coefficient selected by a differentiation word. -/
theorem sum_count_eq_length (word : List σ) : (∑ i : σ, word.count i) = word.length := by
  rw [← List.sum_toFinset_count_eq_length word]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  exact List.count_eq_zero_of_not_mem fun h => hi (List.mem_toFinset.mpr h)

end FivePointEnergy.Tasks.G2.Task_G2_3
