module

public import FivePointEnergy.Tasks.G2.Task_G2_3.FormalEval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The compact point-pair expressions agree with the term lists used in the derivative
recurrence. The comparison is an identity of multivariate formal power series. -/

@[expose] public section

noncomputable section

namespace FivePointEnergy.Tasks.G2.Task_G2_3

open FivePointEnergy.TaskStatements.G2
open FivePointEnergy.TaskStatements.Numerics.G2
open FivePointEnergy.Tasks.G2.Task_G2_6.SlackWeights

@[simp] private theorem formalEvalTerms_nil (q : Coord 4) : formalEvalTerms q [] = 0 := rfl

@[simp] private theorem formalEvalTerms_cons (q : Coord 4) (T : DerivativeTerm)
    (ts : List DerivativeTerm) :
    formalEvalTerms q (T :: ts) = formalTerm q T + formalEvalTerms q ts := by
  simp [formalEvalTerms]

@[simp] private theorem formalEvalTerms_append (q : Coord 4) (s t : List DerivativeTerm) :
    formalEvalTerms q (s ++ t) = formalEvalTerms q s + formalEvalTerms q t := by
  simp [formalEvalTerms]

private theorem formalTerm_combineTerms (q : Coord 4) {T U : DerivativeTerm}
    (h : key T = key U) : formalTerm q (combineTerms T U) = formalTerm q T + formalTerm q U := by
  simp only [key, Prod.mk.injEq] at h
  obtain ⟨h0, h1, h2, h3, hL, hR⟩ := h
  have hexp : U.exp = T.exp := funext fun i => by fin_cases i <;> simp [*]
  simp only [formalTerm, combineTerms, hexp, ← hL, ← hR, Int.cast_add, map_add]
  ring

private theorem formalEvalTerms_mergeFuel (q : Coord 4) (n : ℕ) (l₁ l₂ : List DerivativeTerm) :
    formalEvalTerms q (mergeFuel n l₁ l₂) = formalEvalTerms q l₁ + formalEvalTerms q l₂ := by
  induction n generalizing l₁ l₂ with
  | zero => simp [mergeFuel]
  | succ n ih =>
    cases l₁ with
    | nil => simp [mergeFuel]
    | cons T l₁ =>
      cases l₂ with
      | nil => simp [mergeFuel]
      | cons U l₂ =>
        simp only [mergeFuel]
        split_ifs with h h'
        · simp only [formalEvalTerms_cons, ih, formalTerm_combineTerms q h]
          ring
        · simp only [formalEvalTerms_cons, ih]
          ring
        · simp only [formalEvalTerms_cons, ih]
          ring

private theorem formalEvalTerms_map_termMul (q : Coord 4) (t : DerivativeTerm)
    (l : List DerivativeTerm) :
    formalEvalTerms q (l.map (termMul · t)) = formalEvalTerms q l * formalTerm q t := by
  induction l with
  | nil => simp
  | cons T l ih => simp [ih, formalTerm_termMul, add_mul]

private theorem formalEvalTerms_mulPoly (q : Coord 4) (l s : List DerivativeTerm) :
    formalEvalTerms q (mulPoly l s) = formalEvalTerms q l * formalEvalTerms q s := by
  induction s with
  | nil => simp [mulPoly]
  | cons t s ih =>
    rw [mulPoly, mergeTerms, formalEvalTerms_mergeFuel, formalEvalTerms_map_termMul, ih,
      formalEvalTerms_cons, mul_add]

private theorem formalEvalTerms_polyPow (q : Coord 4) (s : List DerivativeTerm) (k : ℕ) :
    formalEvalTerms q (polyPow s k) = formalEvalTerms q s ^ k := by
  induction k with
  | zero => simp [polyPow, oneTerm, formalTerm, formalNumerator]
  | succ k ih => rw [polyPow, formalEvalTerms_mulPoly, ih, pow_succ]

/-- Formal expansion of the pair potential around `q`. -/
def formalPairBase (q : Coord 4) : TaylorSeries :=
  let a := formalVar q 0
  let b := formalVar q 1
  let c := formalVar q 2
  let d := formalVar q 3
  4 * (1 + 2 * (a * c + b * d) + (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2)) *
    (formalDen q 0 1)⁻¹ * (formalDen q 2 3)⁻¹

/-- Formal expansion of the north-pole potential in the first two coordinates. -/
def formalNorthBase (q : Coord 4) : TaylorSeries :=
  4 * (formalVar q 0 ^ 2 + formalVar q 1 ^ 2) * (formalDen q 0 1)⁻¹

private theorem formalEvalTerms_pairTerms (q : Coord 4) :
    formalEvalTerms q pairTerms = formalPairBase q := by
  simp [pairTerms, formalTerm, formalNumerator, formalPairBase, map_ofNat]
  ring

private theorem formalEvalTerms_northTerms (q : Coord 4) :
    formalEvalTerms q northTerms = formalNorthBase q := by
  simp [northTerms, formalTerm, formalNumerator, formalNorthBase, map_ofNat]
  ring

/-- Forming a power in the monomial representation gives the same pair potential. -/
theorem formalEvalTerms_pairPow (q : Coord 4) (k : ℕ) :
    formalEvalTerms q (polyPow pairTerms k) = formalPairBase q ^ k := by
  rw [formalEvalTerms_polyPow, formalEvalTerms_pairTerms]

/-- Forming a power in the monomial representation gives the same north-pole potential. -/
theorem formalEvalTerms_northPow (q : Coord 4) (k : ℕ) :
    formalEvalTerms q (polyPow northTerms k) = formalNorthBase q ^ k := by
  rw [formalEvalTerms_polyPow, formalEvalTerms_northTerms]

end FivePointEnergy.Tasks.G2.Task_G2_3
