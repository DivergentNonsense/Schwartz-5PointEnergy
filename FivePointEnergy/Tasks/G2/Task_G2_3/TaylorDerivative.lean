module

public import FivePointEnergy.Tasks.G2.Task_G2_3.FormalEval
public import FivePointEnergy.Tasks.G2.Task_G2_3.TaylorCoefficients
public import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The formal series of a translated monomial and its quotient-rule differentiation. -/

@[expose] public section

noncomputable section

open scoped BigOperators
open MvPowerSeries

namespace FivePointEnergy.Tasks.G2.Task_G2_3

open FivePointEnergy.TaskStatements.G2
open FivePointEnergy.Tasks.G2.Task_G2_6.SlackWeights

private theorem pderiv_formalVar (q : Coord 4) (i j : Fin 4) :
    pderiv (R := ℝ) i (formalVar q j) = if j = i then 1 else 0 := by
  by_cases h : j = i
  · subst j
    simp [formalVar]
  · simp [formalVar, h]

private theorem pderiv_formalDen_left (q : Coord 4) (i : Fin 4) :
    pderiv (R := ℝ) i (formalDen q 0 1) = if i.val < 2 then 2 * formalVar q i else 0 := by
  fin_cases i <;> simp [formalDen, pderiv_formalVar]

private theorem pderiv_formalDen_right (q : Coord 4) (i : Fin 4) :
    pderiv (R := ℝ) i (formalDen q 2 3) = if i.val < 2 then 0 else 2 * formalVar q i := by
  fin_cases i <;> simp [formalDen, pderiv_formalVar]

private theorem pderiv_formalNumerator (q : Coord 4) (i : Fin 4) (e : Fin 4 → ℕ) :
    pderiv (R := ℝ) i (formalNumerator q e) =
      (e i : TaylorSeries) * formalNumerator q (Function.update e i (e i - 1)) := by
  fin_cases i <;>
    simp [formalNumerator, Derivation.leibniz, smul_eq_mul, pderiv_formalVar,
      Function.update_of_ne] <;> ring

private theorem formalNumerator_inc (q : Coord 4) (i : Fin 4) (e : Fin 4 → ℕ) :
    formalNumerator q (Function.update e i (e i + 1)) = formalNumerator q e * formalVar q i := by
  fin_cases i <;> simp [formalNumerator, pow_succ, Function.update_of_ne] <;> ring

private theorem pderiv_inv_pow (i : Fin 4) (D : TaylorSeries) (p : ℕ) :
    pderiv (R := ℝ) i (D⁻¹ ^ p) = -(p : TaylorSeries) * D⁻¹ ^ (p + 1) * pderiv (R := ℝ) i D := by
  cases p with
  | zero => simp
  | succ p =>
    rw [pderiv_pow, pderiv_inv', Nat.succ_sub_one,
      show p + 1 + 1 = p + 2 by omega, pow_add D⁻¹ p 2]
    ring

/-- The formal partial derivative obeys the same two-term rule as the analytic monomial. -/
theorem pderiv_formalTerm (q : Coord 4) (i : Fin 4) (T : DerivativeTerm) :
    pderiv (R := ℝ) i (formalTerm q T) = formalEvalTerms q (T.step i) := by
  by_cases h : i.val < 2 <;>
    simp only [h, formalTerm, formalEvalTerms, DerivativeTerm.step, Derivation.leibniz, smul_eq_mul,
      pderiv_C, pderiv_formalNumerator, formalNumerator_inc, pderiv_inv_pow, pderiv_formalDen_left,
      pderiv_formalDen_right, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast,
      map_mul, map_neg, map_ofNat, map_natCast, ite_true, ite_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, mul_zero, add_zero, zero_add] <;> ring

theorem pderiv_formalEvalTerms (q : Coord 4) (i : Fin 4) (ts : List DerivativeTerm) :
    pderiv (R := ℝ) i (formalEvalTerms q ts) = formalEvalTerms q (ts.flatMap (fun T => T.step i)) := by
  induction ts with
  | nil => simp [formalEvalTerms]
  | cons T ts ih =>
    simp only [formalEvalTerms, List.map_cons, List.sum_cons, List.flatMap_cons,
      List.map_append, List.sum_append, map_add]
    rw [pderiv_formalTerm]
    exact congrArg (fun z : TaylorSeries => formalEvalTerms q (T.step i) + z) ih

theorem formalEvalTerms_deriveTerms (q : Coord 4) (word : List (Fin 4)) (ts : List DerivativeTerm) :
    formalEvalTerms q (deriveTerms word ts) =
      word.foldl (fun g i => pderiv (R := ℝ) i g) (formalEvalTerms q ts) := by
  induction word generalizing ts with
  | nil => rfl
  | cons i w ih =>
    simp only [deriveTerms, List.foldl_cons]
    have hh := ih (ts.flatMap (fun T => T.step i))
    simpa only [deriveTerms, ← pderiv_formalEvalTerms] using hh

/-- Differentiation followed by evaluation at the centre is coefficient extraction, with one
factorial for each coordinate's multiplicity. -/
theorem evalTerms_derive_eq_coeff (q : Coord 4) (word : List (Fin 4)) (ts : List DerivativeTerm) :
    evalTerms (deriveTerms word ts) q =
      (∏ i : Fin 4, (word.count i).factorial : ℝ) *
        coeff (Finsupp.equivFunOnFinite.symm (fun i => word.count i)) (formalEvalTerms q ts) := by
  rw [← constantCoeff_formalEvalTerms, ← coeff_zero_eq_constantCoeff, formalEvalTerms_deriveTerms,
    coeff_zero_foldl_pderiv]

theorem mixedPartial_evalTerms_eq_coeff {m : ℕ} (I : Fin m → Fin 4) (ts : List DerivativeTerm)
    (q : Coord 4) : mixedPartial I (evalTerms ts) q =
      (∏ i : Fin 4, ((List.ofFn I).count i).factorial : ℝ) *
        coeff (Finsupp.equivFunOnFinite.symm (fun i => (List.ofFn I).count i))
          (formalEvalTerms q ts) := by
  rw [Task_G2_4.iteratedCorrect, evalTerms_derive_eq_coeff]

end FivePointEnergy.Tasks.G2.Task_G2_3
