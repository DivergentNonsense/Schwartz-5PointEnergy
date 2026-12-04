module

public import FivePointEnergy.TaskStatements.G1
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# G1-1: the three registration matrices and the four Rolle roots (Schwartz v4 §§4.1–4.2, 4.4)

Delivery for `FivePointEnergy.Tasks.G1.Task_G1_1.proof`, target path
`FivePointEnergy/Tasks/G1/Task_G1_1.lean`.

The four fields of `TaskStatements.G1.G1_1` are delivered here.

* `inverse`: the five registration rows `matchingValue i (c.basis k)` times the registered integer
  rows `c.inverseRows k j` give `c.matrixScale` times the identity. This is the 75-entry integer
  check of §4.6.
* `matching`: the interpolant `interpolant c s` satisfies the five registration conditions. The
  double sum over `(i, j)` collapses to the `inverse` identity after one exchange of summation
  order.
* `sameCases`: the middle and the high case give the same polynomial. Both interpolants are written
  in the monomial basis `1, X, X², X⁵, X¹⁰`, where the five coefficient identities are rational
  identities in the five entries of `rhs s`.
* `roots`: `psi s (interpolant c s)` has the roots `1` and `2` from the two derivative rows, and one
  root in each of `(0, 1)` and `(1, 2)`. With `H_s(r) = 1 - r ^ s · P_s(4 - r ^ 2)` the matching
  rows give `H_s(√2) = H_s(√3) = H_s(2) = 0`, while `H_s'(r) = -r ^ (s - 1) · ψ_s(4 - r ^ 2)`, so
  Rolle's theorem on `[√2, √3]` and on `[√3, 2]` supplies the two interior roots.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Polynomial

namespace FivePointEnergy.Tasks.G1.Task_G1_1

open FivePointEnergy.TaskStatements.G1

/-! ### The three rational inverse matrices -/

/-- The five registration rows times the registered inverse rows give `matrixScale` times the
identity, for all three cases. -/
theorem inverse_field (c : Case) (i j : Fin 5) :
    (∑ k : Fin 5, matchingValue i (c.basis k) * (c.inverseRows k j : ℝ)) =
      if i = j then (c.matrixScale : ℝ) else 0 := by
  cases c <;> fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_five, matchingValue, Case.basis, Case.inverseRows, Case.matrixScale] <;>
    norm_num

/-! ### The five registration conditions -/

theorem matrixScale_ne_zero (c : Case) : (c.matrixScale : ℝ) ≠ 0 := by
  cases c <;> norm_num [Case.matrixScale]

theorem matchingValue_add (m : Fin 5) (P Q : Polynomial ℝ) :
    matchingValue m (P + Q) = matchingValue m P + matchingValue m Q := by
  fin_cases m <;> simp [matchingValue] <;> ring

theorem matchingValue_sum (m : Fin 5) (f : Fin 5 → Polynomial ℝ) :
    matchingValue m (∑ i, f i) = ∑ i, matchingValue m (f i) := by
  rw [Fin.sum_univ_five, Fin.sum_univ_five]
  simp only [matchingValue_add]

theorem matchingValue_C_mul (m : Fin 5) (a : ℝ) (P : Polynomial ℝ) :
    matchingValue m (C a * P) = a * matchingValue m P := by
  fin_cases m <;> simp [matchingValue] <;> ring

/-- The interpolant satisfies the five registration conditions. -/
theorem matching_field (c : Case) (s : ℝ) : Matching 1 s (interpolant c s) := by
  intro m
  simp only [one_mul]
  unfold interpolant
  rw [matchingValue_sum]
  simp_rw [matchingValue_C_mul]
  have hsc : (c.matrixScale : ℝ) ≠ 0 := matrixScale_ne_zero c
  calc ∑ i : Fin 5, coeff c s i * matchingValue m (c.basis i)
      = ∑ i : Fin 5, (1 / (c.matrixScale : ℝ)) *
          (∑ j : Fin 5, (c.inverseRows i j : ℝ) * rhs s j * matchingValue m (c.basis i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold coeff
        rw [← Finset.sum_mul]
        ring
    _ = (1 / (c.matrixScale : ℝ)) *
          ∑ i : Fin 5, ∑ j : Fin 5,
            (c.inverseRows i j : ℝ) * rhs s j * matchingValue m (c.basis i) := by
        rw [← Finset.mul_sum]
    _ = (1 / (c.matrixScale : ℝ)) *
          ∑ j : Fin 5, ∑ i : Fin 5,
            (c.inverseRows i j : ℝ) * rhs s j * matchingValue m (c.basis i) := by
        rw [Finset.sum_comm]
    _ = (1 / (c.matrixScale : ℝ)) *
          ∑ j : Fin 5, rhs s j *
            (∑ i : Fin 5, matchingValue m (c.basis i) * (c.inverseRows i j : ℝ)) := by
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = (1 / (c.matrixScale : ℝ)) *
          ∑ j : Fin 5, rhs s j * (if m = j then (c.matrixScale : ℝ) else 0) := by
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [inverse_field c m j]
    _ = (1 / (c.matrixScale : ℝ)) * (rhs s m * (c.matrixScale : ℝ)) := by
        congr 1
        simp [mul_ite, Finset.sum_ite_eq]
    _ = rhs s m := by
        field_simp [hsc]

/-! ### The two mixed potentials give the same interpolant -/

/-- The middle-case interpolant in the monomial basis `1, X, X², X⁵, X¹⁰`. -/
theorem interpolant_middle_form (s : ℝ) :
    interpolant .middle s =
      C (coeff .middle s 0) + C (coeff .middle s 1) * X +
      C (coeff .middle s 2 + 102 * coeff .middle s 4) * X ^ 2 +
      C (coeff .middle s 3 + 28 * coeff .middle s 4) * X ^ 5 +
      C (coeff .middle s 4) * X ^ 10 := by
  unfold interpolant
  rw [Fin.sum_univ_five]
  simp [Case.basis, map_ofNat]
  ring

/-- The high-case interpolant in the same monomial basis. -/
theorem interpolant_high_form (s : ℝ) :
    interpolant .high s =
      C (coeff .high s 0) + C (coeff .high s 1 - 25 * coeff .high s 3) * X +
      C (coeff .high s 2 + 68 * coeff .high s 4) * X ^ 2 +
      C (coeff .high s 3 + 13 * coeff .high s 4) * X ^ 5 +
      C (coeff .high s 4) * X ^ 10 := by
  unfold interpolant
  rw [Fin.sum_univ_five]
  simp [Case.basis, map_ofNat]
  ring

/-- The five coefficient identities behind the equality of the two interpolants. -/
theorem coeff_identities (s : ℝ) :
    coeff .middle s 0 = coeff .high s 0 ∧
    coeff .middle s 1 = coeff .high s 1 - 25 * coeff .high s 3 ∧
    coeff .middle s 2 + 102 * coeff .middle s 4 = coeff .high s 2 + 68 * coeff .high s 4 ∧
    coeff .middle s 3 + 28 * coeff .middle s 4 = coeff .high s 3 + 13 * coeff .high s 4 ∧
    coeff .middle s 4 = coeff .high s 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals unfold coeff
  all_goals simp [Fin.sum_univ_five, Case.inverseRows, Case.matrixScale]
  all_goals field_simp
  all_goals ring

/-- Cases 2 and 3 produce the same polynomial. -/
theorem sameCases_field (s : ℝ) : interpolant .middle s = interpolant .high s := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := coeff_identities s
  rw [interpolant_middle_form, interpolant_high_form, h0, h1, h2, h3, h4]

/-! ### The four Rolle roots -/

/-- The auxiliary function `H_s(r) = 1 - r ^ s · P_s(4 - r ^ 2)` of v4 §4.2. -/
def H (s : ℝ) (P : Polynomial ℝ) (r : ℝ) : ℝ := 1 - r ^ s * P.eval (4 - r ^ 2)

theorem rpow_mul_cancel_of_add_zero {a : ℝ} (ha : 0 < a) {x y : ℝ} (h : x + y = 0) :
    a ^ x * a ^ y = 1 := by
  rw [← Real.rpow_add ha, h, Real.rpow_zero]

/-- The derivative of `H_s` is `-r ^ (s - 1) · ψ_s(4 - r ^ 2)`. -/
theorem H_hasDerivAt {s : ℝ} (P : Polynomial ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (H s P) (-(r ^ (s - 1) * (psi s P).eval (4 - r ^ 2))) r := by
  unfold H
  have h1 : HasDerivAt (fun x : ℝ => x ^ s) (s * r ^ (s - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hr))
  have h2 : HasDerivAt (fun x : ℝ => 4 - x ^ 2) (-2 * r) r := by
    refine ((hasDerivAt_const r (4 : ℝ)).sub ((hasDerivAt_id r).pow 2)).congr_deriv ?_
    simp
  have h3 : HasDerivAt (fun x : ℝ => P.eval (4 - x ^ 2))
      (P.derivative.eval (4 - r ^ 2) * (-2 * r)) r := by
    let Q : Polynomial ℝ := C 4 - X * X
    have hQe (x : ℝ) : Q.eval x = 4 - x ^ 2 := by
      simp [Q]
      ring
    have hQd : Q.derivative = -2 * X := by
      simp [Q, Polynomial.derivative_sub, Polynomial.derivative_mul]
      ring
    have hfun : (fun x : ℝ => P.eval (4 - x ^ 2)) = (fun x : ℝ => (P.comp Q).eval x) := by
      ext x
      rw [Polynomial.eval_comp, hQe]
    rw [hfun]
    refine ((P.comp Q).hasDerivAt r).congr_deriv ?_
    rw [Polynomial.derivative_comp, hQd]
    simp [Polynomial.eval_comp, hQe]
    ring
  have h4 := (hasDerivAt_const r (1 : ℝ)).sub (h1.mul h3)
  refine h4.congr_deriv ?_
  have hrpow : r ^ s = r ^ (s - 1) * r := by
    conv_lhs => rw [show s = s - 1 + 1 by ring]
    rw [Real.rpow_add hr, Real.rpow_one]
  have hpsi : (psi s P).eval (4 - r ^ 2) =
      s * P.eval (4 - r ^ 2) - 2 * r ^ 2 * P.derivative.eval (4 - r ^ 2) := by
    simp [psi]
  rw [hpsi, hrpow]
  ring

theorem H_sqrt_two {s : ℝ} {P : Polynomial ℝ} (hP : P.eval 2 = rhs s 0) :
    H s P (Real.sqrt 2) = 0 := by
  unfold H
  have hsq : 4 - (Real.sqrt 2) ^ 2 = 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hsq, hP]
  have hq : rhs s 0 = (2 : ℝ) ^ (-s / 2) := by simp [rhs]
  rw [hq]
  have hroot : (Real.sqrt 2) ^ s = (2 : ℝ) ^ (s / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  rw [hroot, rpow_mul_cancel_of_add_zero (by norm_num) (by ring)]
  ring

theorem H_sqrt_three {s : ℝ} {P : Polynomial ℝ} (hP : P.eval 1 = rhs s 1) :
    H s P (Real.sqrt 3) = 0 := by
  unfold H
  have hsq : 4 - (Real.sqrt 3) ^ 2 = 1 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hsq, hP]
  have hq : rhs s 1 = (3 : ℝ) ^ (-s / 2) := by simp [rhs]
  rw [hq]
  have hroot : (Real.sqrt 3) ^ s = (3 : ℝ) ^ (s / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    ring
  rw [hroot, rpow_mul_cancel_of_add_zero (by norm_num) (by ring)]
  ring

theorem H_two {s : ℝ} {P : Polynomial ℝ} (hP : P.eval 0 = rhs s 2) : H s P 2 = 0 := by
  unfold H
  have hsq : (4 : ℝ) - 2 ^ 2 = 0 := by norm_num
  rw [hsq, hP]
  have hq : rhs s 2 = (4 : ℝ) ^ (-s / 2) := by simp [rhs]
  rw [hq]
  have h4 : (4 : ℝ) ^ (-s / 2) = (2 : ℝ) ^ (-s) := by
    have h42 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h42, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  rw [h4, rpow_mul_cancel_of_add_zero (by norm_num) (by ring)]
  ring

/-- Rolle's theorem applied to `H_s` on `[a, b]` with `0 < a` yields a root of `ψ_s`
at `4 - c ^ 2` for some `c ∈ (a, b)`. -/
theorem rolle_root {s : ℝ} {P : Polynomial ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hfa : H s P a = 0) (hfb : H s P b = 0) :
    ∃ c ∈ Set.Ioo a b, (psi s P).eval (4 - c ^ 2) = 0 := by
  have hcont : ContinuousOn (H s P) (Set.Icc a b) := fun x hx =>
    (H_hasDerivAt P (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero hab hcont (hfa.trans hfb.symm)
    fun x hx => H_hasDerivAt P (lt_trans ha hx.1)
  refine ⟨c, hc, ?_⟩
  have hpos : 0 < c := lt_trans ha hc.1
  have hne : c ^ (s - 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hpos _)
  have hmul : c ^ (s - 1) * (psi s P).eval (4 - c ^ 2) = 0 := by
    have : -(c ^ (s - 1) * (psi s P).eval (4 - c ^ 2)) = 0 := hc0
    linarith
  exact (mul_eq_zero.mp hmul).resolve_left hne


theorem psi_eval (s : ℝ) (P : Polynomial ℝ) (t : ℝ) :
    (psi s P).eval t = s * P.eval t - 2 * (4 - t) * P.derivative.eval t := by
  simp only [psi, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_ofNat, Polynomial.eval_X]

/-- The four Rolle roots of `ψ_s` for every case and every real `s`. -/
theorem roots_field (c : Case) (s : ℝ) : FourRolleRoots (psi s (interpolant c s)) := by
  set P := interpolant c s
  have hm (i : Fin 5) : matchingValue i P = rhs s i := by
    have h := matching_field c s i
    simpa using h
  have hev2 : P.eval 2 = rhs s 0 := by simpa [matchingValue] using hm 0
  have hev1 : P.eval 1 = rhs s 1 := by simpa [matchingValue] using hm 1
  have hev0 : P.eval 0 = rhs s 2 := by simpa [matchingValue] using hm 2
  have hd2 : 4 * P.derivative.eval 2 = rhs s 3 := by simpa [matchingValue] using hm 3
  have hd1 : 6 * P.derivative.eval 1 = rhs s 4 := by simpa [matchingValue] using hm 4
  have hq0 : rhs s 0 = (2 : ℝ) ^ (-s / 2) := by simp [rhs]
  have hq1 : rhs s 1 = (3 : ℝ) ^ (-s / 2) := by simp [rhs]
  have hq3 : rhs s 3 = s * (2 : ℝ) ^ (-s / 2) := by simp [rhs]
  have hq4 : rhs s 4 = s * (3 : ℝ) ^ (-s / 2) := by simp [rhs]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (psi s P).eval 1 = 0
    have h6 : 2 * (4 - (1 : ℝ)) * P.derivative.eval 1 = rhs s 4 := by
      have : 2 * (4 - (1 : ℝ)) = 6 := by norm_num
      rw [this]
      exact hd1
    rw [psi_eval, hev1, hq1, h6, hq4]
    ring
  · show (psi s P).eval 2 = 0
    have h4' : 2 * (4 - (2 : ℝ)) * P.derivative.eval 2 = rhs s 3 := by
      have : 2 * (4 - (2 : ℝ)) = 4 := by norm_num
      rw [this]
      exact hd2
    rw [psi_eval, hev2, hq0, h4', hq3]
    ring
  · obtain ⟨d, hd, hroot⟩ := rolle_root (P := P) (a := Real.sqrt 3) (b := 2)
      (Real.sqrt_pos.mpr (by norm_num))
      (by
        have h : Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        have h4 : Real.sqrt 4 = 2 := by
          have h42 : (4 : ℝ) = 2 ^ 2 := by norm_num
          rw [h42, Real.sqrt_sq (by norm_num)]
        rwa [h4] at h)
      (H_sqrt_three hev1) (H_two hev0)
    refine ⟨4 - d ^ 2, ⟨?_, ?_⟩, hroot⟩
    · have hhi : d ^ 2 < 2 ^ 2 :=
        pow_lt_pow_left₀ hd.2 (le_of_lt (lt_trans (Real.sqrt_pos.mpr (by norm_num)) hd.1))
          (by norm_num)
      linarith
    · have hlo : (Real.sqrt 3) ^ 2 < d ^ 2 :=
        pow_lt_pow_left₀ hd.1 (Real.sqrt_nonneg 3) (by norm_num)
      rw [Real.sq_sqrt (by norm_num)] at hlo
      linarith
  · obtain ⟨d, hd, hroot⟩ := rolle_root (P := P) (a := Real.sqrt 2) (b := Real.sqrt 3)
      (Real.sqrt_pos.mpr (by norm_num))
      (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
      (H_sqrt_two hev2) (H_sqrt_three hev1)
    refine ⟨4 - d ^ 2, ⟨?_, ?_⟩, hroot⟩
    · have hhi : d ^ 2 < (Real.sqrt 3) ^ 2 :=
        pow_lt_pow_left₀ hd.2 (le_of_lt (lt_trans (Real.sqrt_pos.mpr (by norm_num)) hd.1))
          (by norm_num)
      rw [Real.sq_sqrt (by norm_num)] at hhi
      linarith
    · have hlo : (Real.sqrt 2) ^ 2 < d ^ 2 :=
        pow_lt_pow_left₀ hd.1 (Real.sqrt_nonneg 2) (by norm_num)
      rw [Real.sq_sqrt (by norm_num)] at hlo
      linarith

/-! ### The delivery -/

theorem proof : FivePointEnergy.TaskStatements.G1.G1_1 :=
  ⟨inverse_field, matching_field, sameCases_field, roots_field⟩

end FivePointEnergy.Tasks.G1.Task_G1_1

-- Local axiom audit (the project's `verify_task.py` repeats this on the delivered module).
#print axioms FivePointEnergy.Tasks.G1.Task_G1_1.proof
