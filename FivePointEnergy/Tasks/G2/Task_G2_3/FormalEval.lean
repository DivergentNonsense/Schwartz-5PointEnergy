module

public import FivePointEnergy.Tasks.G2.Task_G2_6.SlackWeights
public import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The formal series of a translated monomial. -/

@[expose] public section

noncomputable section

open scoped BigOperators
open MvPowerSeries

namespace FivePointEnergy.Tasks.G2.Task_G2_3

open FivePointEnergy.TaskStatements.G2
open FivePointEnergy.Tasks.G2.Task_G2_6.SlackWeights

abbrev TaylorSeries := MvPowerSeries (Fin 4) ℝ

def formalVar (q : Coord 4) (i : Fin 4) : TaylorSeries := C (q i) + X i

def formalDen (q : Coord 4) (i j : Fin 4) : TaylorSeries :=
  1 + formalVar q i ^ 2 + formalVar q j ^ 2

def formalNumerator (q : Coord 4) (e : Fin 4 → ℕ) : TaylorSeries :=
  formalVar q 0 ^ e 0 * formalVar q 1 ^ e 1 * formalVar q 2 ^ e 2 * formalVar q 3 ^ e 3

def formalTerm (q : Coord 4) (T : DerivativeTerm) : TaylorSeries :=
  C (T.coeff : ℝ) * formalNumerator q T.exp *
    (formalDen q 0 1)⁻¹ ^ T.leftPower * (formalDen q 2 3)⁻¹ ^ T.rightPower

def formalEvalTerms (q : Coord 4) (ts : List DerivativeTerm) : TaylorSeries :=
  (ts.map (formalTerm q)).sum

@[simp] theorem constantCoeff_formalVar (q : Coord 4) (i : Fin 4) :
    constantCoeff (formalVar q i) = q i := by
  simp [formalVar]

@[simp] theorem constantCoeff_formalDen (q : Coord 4) (i j : Fin 4) :
    constantCoeff (formalDen q i j) = 1 + q i ^ 2 + q j ^ 2 := by
  simp [formalDen]

theorem constantCoeff_formalTerm (q : Coord 4) (T : DerivativeTerm) :
    constantCoeff (formalTerm q T) = T.eval q := by
  simp only [formalTerm, formalNumerator, DerivativeTerm.eval, map_mul, map_pow,
    constantCoeff_C, constantCoeff_formalVar, constantCoeff_inv, constantCoeff_formalDen,
    Fin.prod_univ_four, mul_inv, inv_pow, div_eq_mul_inv]
  ring

theorem constantCoeff_formalEvalTerms (q : Coord 4) (ts : List DerivativeTerm) :
    constantCoeff (formalEvalTerms q ts) = evalTerms ts q := by
  simp [formalEvalTerms, evalTerms, map_list_sum, List.map_map, Function.comp_def,
    constantCoeff_formalTerm]

theorem formalTerm_termMul (q : Coord 4) (T U : DerivativeTerm) :
    formalTerm q (termMul T U) = formalTerm q T * formalTerm q U := by
  simp only [formalTerm, formalNumerator, termMul, Int.cast_mul, map_mul, Pi.add_apply, pow_add]
  ring

end FivePointEnergy.Tasks.G2.Task_G2_3
