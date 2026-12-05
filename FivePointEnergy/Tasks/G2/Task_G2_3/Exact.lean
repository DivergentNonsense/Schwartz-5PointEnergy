module

public import FivePointEnergy.Tasks.G2.Task_G2_6.SlackWeights
public import FivePointEnergy.Tasks.G2.Task_G2_6.Energy
public import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact arithmetic for the mixed derivatives of the rational point-pair terms at the centre. -/

@[expose] public section

open scoped BigOperators

namespace FivePointEnergy.Tasks.G2.Task_G2_3

open FivePointEnergy.TaskStatements.G2
open Task_G2_6.Energy Task_G2_6.SlackWeights

abbrev Quad := QuadraticAlgebra ℚ 3 0

def scalar (r : ℚ) : Quad := algebraMap ℚ Quad r

noncomputable def realValue : Quad →ₐ[ℚ] ℝ :=
  QuadraticAlgebra.lift ⟨Real.sqrt 3, by
    rw [← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num [Rat.smul_def]⟩

@[simp] theorem realValue_scalar (r : ℚ) : realValue (scalar r) = (r : ℝ) := by
  exact realValue.commutes r

theorem realValue_eq (x : Quad) : realValue x = (x.re : ℝ) + (x.im : ℝ) * Real.sqrt 3 := by
  rw [realValue, QuadraticAlgebra.lift_apply_apply]
  simp [Rat.smul_def]

/-- The seven centre coordinates in `ℚ(√3)`. -/
def exactCenter : Fin 7 → Quad := ![1, 0, ⟨0, -1 / 3⟩, -1, 0, 0, ⟨0, 1 / 3⟩]

def selectedCenter {n : ℕ} (sel : Fin n → Option (Fin 7)) (i : Fin n) : Quad :=
  match sel i with
  | none => 0
  | some j => exactCenter j

theorem selectedCenter_real {n : ℕ} (sel : Fin n → Option (Fin 7)) :
    WithLp.toLp 2 (fun i => realValue (selectedCenter sel i)) = selMap sel tbpCenter := by
  ext i
  rw [selMap_apply]
  cases h : sel i with
  | none => simp [selectedCenter, pick, h]
  | some j =>
      fin_cases j <;> simp [selectedCenter, pick, h, exactCenter, tbpCenter, realValue_eq, QuadraticAlgebra.re_one,
        QuadraticAlgebra.im_one] <;> ring

/-- The square of every individual centre coordinate is rational. -/
theorem selectedCenter_square {n : ℕ} (sel : Fin n → Option (Fin 7)) (i : Fin n) :
    ((selectedCenter sel i) ^ 2).im = 0 := by
  cases h : sel i with
  | none => simp [selectedCenter, h]
  | some j => simp only [selectedCenter, h]; fin_cases j <;> decide +kernel

def denom (q : Fin 4 → Quad) (i j : Fin 4) : ℚ := 1 + ((q i) ^ 2).re + ((q j) ^ 2).re

private theorem denom_cast (q : Fin 4 → Quad) (hq : ∀ i, ((q i) ^ 2).im = 0) (i j : Fin 4) :
    (denom q i j : ℝ) = 1 + (realValue (q i)) ^ 2 + (realValue (q j)) ^ 2 := by
  simp only [denom, Rat.cast_add, Rat.cast_one, ← map_pow]
  rw [realValue_eq ((q i) ^ 2), realValue_eq ((q j) ^ 2), hq i, hq j]
  simp

def evalTermQ (q : Fin 4 → Quad) (T : DerivativeTerm) : Quad :=
  scalar ((T.coeff : ℚ) / (denom q 0 1 ^ T.leftPower * denom q 2 3 ^ T.rightPower)) *
    (q 0 ^ T.exp 0 * q 1 ^ T.exp 1 * q 2 ^ T.exp 2 * q 3 ^ T.exp 3)

theorem real_evalTermQ (q : Fin 4 → Quad) (hq : ∀ i, ((q i) ^ 2).im = 0) (T : DerivativeTerm) :
    realValue (evalTermQ q T) = T.eval (WithLp.toLp 2 (fun i => realValue (q i))) := by
  simp only [evalTermQ, map_mul, map_pow, realValue_scalar, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_intCast, denom_cast q hq, DerivativeTerm.eval, Fin.prod_univ_four]
  ring

/-- A monomial can contribute after the listed differentiations only if there are enough
occurrences of each coordinate that is zero at the evaluation point. -/
def survives (q : Fin 4 → Quad) (word : List (Fin 4)) (T : DerivativeTerm) : Bool :=
  T.coeff != 0 && (List.finRange 4).all (fun i => q i != 0 || decide (T.exp i ≤ word.count i))

def evalMonomialQ (q : Fin 4 → Quad) : List (Fin 4) → DerivativeTerm → Quad
  | [], T => evalTermQ q T
  | i :: word, T =>
      if survives q (i :: word) T then ((T.step i).map (evalMonomialQ q word)).sum else 0

def evalWordQ (q : Fin 4 → Quad) (word : List (Fin 4)) (terms : List DerivativeTerm) : Quad :=
  (terms.map (fun T => evalMonomialQ q word T)).sum

private theorem deriveTerms_append (w : List (Fin 4)) (a b : List DerivativeTerm) :
    deriveTerms w (a ++ b) = deriveTerms w a ++ deriveTerms w b := by
  induction w generalizing a b with
  | nil => rfl
  | cons i w ih =>
      change deriveTerms w ((a ++ b).flatMap (fun T => T.step i)) =
        deriveTerms w (a.flatMap (fun T => T.step i)) ++ deriveTerms w (b.flatMap (fun T => T.step i))
      rw [List.flatMap_append, ih]

private theorem deriveTerms_nil (w : List (Fin 4)) : deriveTerms w [] = [] := by
  induction w with
  | nil => rfl
  | cons i w ih => exact ih

private theorem evalTerms_derive_cons (w : List (Fin 4)) (T : DerivativeTerm)
    (ts : List DerivativeTerm) (q : Coord 4) :
    evalTerms (deriveTerms w (T :: ts)) q =
      evalTerms (deriveTerms w [T]) q + evalTerms (deriveTerms w ts) q := by
  change evalTerms (deriveTerms w ([T] ++ ts)) q = _
  rw [deriveTerms_append, evalTerms_append]

private theorem evalTerms_derive_pair (w : List (Fin 4)) (T U : DerivativeTerm) (q : Coord 4) :
    evalTerms (deriveTerms w [T, U]) q =
      evalTerms (deriveTerms w [T]) q + evalTerms (deriveTerms w [U]) q :=
  evalTerms_derive_cons w T [U] q

private theorem evalTerms_derive_zero_coeff (w : List (Fin 4)) (T : DerivativeTerm)
    (q : Coord 4) (ht : T.coeff = 0) : evalTerms (deriveTerms w [T]) q = 0 := by
  induction w generalizing T with
  | nil => simp [deriveTerms, DerivativeTerm.eval, ht]
  | cons i w ih =>
      simp only [deriveTerms, List.foldl_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      change evalTerms (deriveTerms w (T.step i)) q = 0
      simp only [DerivativeTerm.step]
      rw [evalTerms_derive_pair, ih _ (by simp [ht]), ih _ (by simp [ht]), add_zero]

private theorem evalTerms_derive_zero_coord (w : List (Fin 4)) (T : DerivativeTerm)
    (q : Coord 4) (j : Fin 4) (hj : q j = 0) (ht : w.count j < T.exp j) :
    evalTerms (deriveTerms w [T]) q = 0 := by
  induction w generalizing T with
  | nil =>
      have he : T.exp j ≠ 0 := by simpa using Nat.ne_of_gt ht
      simp only [deriveTerms, List.foldl_nil, evalTerms_cons, evalTerms_nil, add_zero,
        DerivativeTerm.eval]
      have hprod : (∏ i : Fin 4, q i ^ T.exp i) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        rw [hj, zero_pow he]
      simp [hprod]
  | cons i w ih =>
      simp only [deriveTerms, List.foldl_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      change evalTerms (deriveTerms w (T.step i)) q = 0
      simp only [DerivativeTerm.step]
      rw [evalTerms_derive_pair]
      have hdrop : w.count j < Function.update T.exp i (T.exp i - 1) j := by
        by_cases h : i = j
        · subst h
          simp at ht ⊢
          omega
        · simp [h, Ne.symm h, Function.update_of_ne] at ht ⊢
          exact ht
      have hraise : w.count j < Function.update T.exp i (T.exp i + 1) j := by
        by_cases h : i = j
        · subst h
          simp at ht ⊢
          omega
        · simp [h, Ne.symm h, Function.update_of_ne] at ht ⊢
          exact ht
      rw [ih _ hdrop, ih _ hraise, add_zero]

theorem evalTerms_derive_pruned (q : Fin 4 → Quad) (word : List (Fin 4))
    (T : DerivativeTerm) (hp : survives q word T = false) :
    evalTerms (deriveTerms word [T]) (WithLp.toLp 2 (fun i => realValue (q i))) = 0 := by
  by_cases hc : T.coeff = 0
  · exact evalTerms_derive_zero_coeff word T _ hc
  · have hnot : ¬ ∀ i, q i ≠ 0 ∨ T.exp i ≤ word.count i := by
      intro h
      have ht : survives q word T = true := by
        simp only [survives, Bool.and_eq_true, bne_iff_ne, ne_eq, hc, not_false_eq_true,
          true_and, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        exact fun i _ => h i
      rw [ht] at hp
      contradiction
    push Not at hnot
    obtain ⟨i, hi, hcount⟩ := hnot
    exact evalTerms_derive_zero_coord word T _ i (by simp [hi]) hcount

theorem real_evalMonomialQ (q : Fin 4 → Quad) (hq : ∀ i, ((q i)^2).im = 0)
    (word : List (Fin 4)) (T : DerivativeTerm) :
    realValue (evalMonomialQ q word T) =
      evalTerms (deriveTerms word [T]) (WithLp.toLp 2 (fun i => realValue (q i))) := by
  induction word generalizing T with
  | nil => simp [evalMonomialQ, deriveTerms, real_evalTermQ _ hq]
  | cons i w ih =>
      rw [evalMonomialQ]
      split_ifs with h
      · simp only [deriveTerms, List.foldl_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        change realValue (((T.step i).map (evalMonomialQ q w)).sum) =
          evalTerms (deriveTerms w (T.step i)) _
        simp only [DerivativeTerm.step, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          map_add, ih, add_zero]
        rw [evalTerms_derive_pair]
      · have hp : survives q (i :: w) T = false := Bool.eq_false_iff.mpr h
        rw [map_zero, evalTerms_derive_pruned q _ T hp]

theorem real_evalWordQ (q : Fin 4 → Quad) (hq : ∀ i, ((q i) ^ 2).im = 0)
    (word : List (Fin 4)) (terms : List DerivativeTerm) :
    realValue (evalWordQ q word terms) =
      evalTerms (deriveTerms word terms) (WithLp.toLp 2 (fun i => realValue (q i))) := by
  induction terms with
  | nil => simp [evalWordQ, deriveTerms_nil]
  | cons T ts ih =>
      rw [evalTerms_derive_cons, ← ih, ← real_evalMonomialQ q hq word T]
      simp [evalWordQ]

/-- Pack a north-pole term in the same four coordinates as an ordinary pair term. -/
def northSel4 (i : Fin 4) : Fin 4 → Option (Fin 7) :=
  ![northSel i 0, northSel i 1, none, none]

theorem northSel4_real (i : Fin 4) :
    WithLp.toLp 2 (fun j => realValue (selectedCenter (northSel4 i) j)) =
      embed (selMap (northSel i) tbpCenter) := by
  rw [embed_apply, ← selectedCenter_real]
  ext j
  fin_cases j <;> simp [selectedCenter, northSel4]

def centerNorthQ (k : ℕ) (i : Fin 4) {m : ℕ} (word : Fin m → Fin 2) : Quad :=
  evalWordQ (selectedCenter (northSel4 i)) (List.ofFn (fun j => Fin.castLE (by decide) (word j)))
    (polyPow northTerms k)

def centerPairQ (k : ℕ) (i j : Fin 4) {m : ℕ} (word : Fin m → Fin 4) : Quad :=
  evalWordQ (selectedCenter (pairSel i j)) (List.ofFn word) (polyPow pairTerms k)

theorem real_centerNorthQ (k : ℕ) (i : Fin 4) {m : ℕ} (word : Fin m → Fin 2) :
    realValue (centerNorthQ k i word) =
      mixedPartial word (northPower k) (selMap (northSel i) tbpCenter) := by
  rw [centerNorthQ, real_evalWordQ _ (selectedCenter_square _), northSel4_real,
    ← Task_G2_4.iteratedCorrect]
  have hfun : northPower k = evalTerms (polyPow northTerms k) ∘ embed := by
    funext p
    simp only [Function.comp_apply, evalTerms_polyPow, evalTerms_northTerms_embed, northPower]
  unfold mixedPartial
  rw [hfun, ContinuousLinearMap.iteratedFDeriv_comp_right embed
    (Task_G2_4.contDiff_evalTerms _) _ le_top]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, embed_coordDirection]

theorem real_centerPairQ (k : ℕ) (i j : Fin 4) {m : ℕ} (word : Fin m → Fin 4) :
    realValue (centerPairQ k i j word) =
      mixedPartial word (pairPower k) (selMap (pairSel i j) tbpCenter) := by
  rw [centerPairQ, real_evalWordQ _ (selectedCenter_square _), selectedCenter_real,
    ← Task_G2_4.iteratedCorrect]
  congr 1
  funext q
  rw [evalTerms_polyPow, evalTerms_pairTerms, pairPower]

end FivePointEnergy.Tasks.G2.Task_G2_3
