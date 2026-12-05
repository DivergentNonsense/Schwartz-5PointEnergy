module

public import FivePointEnergy.TaskStatements.G1
public import FivePointEnergy.Tasks.G1.Task_G1_1
public import FivePointEnergy.Tasks.G1.Task_G1_3.LowerOfRoots
public import FivePointEnergy.Tasks.G1.Task_G1_N.Matching
public import FivePointEnergy.Tasks.G1.Task_G1_N.DeltaPositive
public import FivePointEnergy.Tasks.G1.Task_G1_N.CoefficientsAndOrigin
public import FivePointEnergy.Tasks.G1.Task_G1_N.EnergyComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # G1-N: four simple roots and pointwise lower bound for `-2 < s < 0`

Completes the analytic core of `TaskStatements.G1.G1_N` on top of the verified
registration (`Matching`), endpoint derivative positivity (`DeltaPositive`),
coefficient and origin signs (`CoefficientsAndOrigin`), and energy comparison
(`EnergyComparison`).

* `fourRolleRoots`: `Matching (-1) s (negativeInterpolant s)` gives `psi s P` the
  two derivative roots `1, 2`, and applying `Task_G1_1.rolle_root` to `-P` on
  `[√3, 2]` and `[√2, √3]` yields interior roots `u ∈ (0, 1)` and `v ∈ (1, 2)`.
* `fourSimpleRoots`: since `negativeInterpolant s` has degree 5, `psi s P` is a
  quintic. Dividing by `(t - 1)(t - 2)(t - u)(t - v)` leaves a linear factor
  `k₅ t + g₀` whose values at `0` and `4` are strictly positive by `DeltaPositive`
  and `s < 0`, `P(4) < 0` (`CoefficientsAndOrigin`). Hence `k₅ t + g₀ > 0` on
  `[0, 4]`, so `u, 1, v, 2` are the only roots in `[0, 4]` and all four are simple.
* `pointwiseLower`: the factorization gives the alternating sign of `psi s P` on
  `(0, u)`, `(u, 1)`, `(1, v)`, `(v, 2)`, `(2, 4)`. On each closed subinterval of
  `[0, 4)`, the derivative formula `ratio' = -(1/2)(4 - t)^(s/2 - 1) psi_s` makes
  `ratio s P t = P(t)(4 - t)^(s/2) ≤ -1`, which converts to `P(4 - r²) ≤ riesz s (r²)`.
* `certificate` and `proof_of_tumanov`: assemble the full unconditional
  `G1_N.certificate` field and reduce `G1_N` purely to `TumanovMinimum`.

Reference: Richard Evan Schwartz, The Phase Transition in 5 Point Energy Minimization,
arXiv:1610.03303v3 (2016), §§6.1, 6.5; Divide and Conquer, arXiv:2301.05090v4 (2026),
Theorem 3.14.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace FivePointEnergy.Tasks.G1.Task_G1_N.PointwiseLower

open FivePointEnergy.Contracts FivePointEnergy.TaskStatements.G1
open FivePointEnergy.Tasks.G1.Task_G1_3

/-! ### Four Rolle roots for the negative-exponent interpolant -/

/-- The quintic `ψ_s(negativeInterpolant s)` has roots `1, 2` and one root each in
`(0, 1)` and `(1, 2)`, for every real `s`. -/
theorem fourRolleRoots (s : ℝ) : FourRolleRoots (psi s (negativeInterpolant s)) := by
  set P := negativeInterpolant s
  have hm (i : Fin 5) : matchingValue i P = -rhs s i := by
    simpa using Matching.matching s i
  have hev2 : P.eval 2 = -rhs s 0 := by simpa [matchingValue] using hm 0
  have hev1 : P.eval 1 = -rhs s 1 := by simpa [matchingValue] using hm 1
  have hev0 : P.eval 0 = -rhs s 2 := by simpa [matchingValue] using hm 2
  have hd2 : 4 * P.derivative.eval 2 = -rhs s 3 := by simpa [matchingValue] using hm 3
  have hd1 : 6 * P.derivative.eval 1 = -rhs s 4 := by simpa [matchingValue] using hm 4
  have hneg_ev2 : (-P).eval 2 = rhs s 0 := by rw [Polynomial.eval_neg, hev2, neg_neg]
  have hneg_ev1 : (-P).eval 1 = rhs s 1 := by rw [Polynomial.eval_neg, hev1, neg_neg]
  have hneg_ev0 : (-P).eval 0 = rhs s 2 := by rw [Polynomial.eval_neg, hev0, neg_neg]
  have hpsi_neg (z : ℝ) : (psi s (-P)).eval z = -((psi s P).eval z) := by
    rw [Task_G1_1.psi_eval, Task_G1_1.psi_eval]
    simp only [Polynomial.eval_neg, Polynomial.derivative_neg]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (psi s P).eval 1 = 0
    have h6 : 2 * (4 - (1 : ℝ)) * P.derivative.eval 1 = -rhs s 4 := by linarith [hd1]
    rw [Task_G1_1.psi_eval, hev1, h6]
    simp [rhs]
  · show (psi s P).eval 2 = 0
    have h4 : 2 * (4 - (2 : ℝ)) * P.derivative.eval 2 = -rhs s 3 := by linarith [hd2]
    rw [Task_G1_1.psi_eval, hev2, h4]
    simp [rhs]
  · obtain ⟨d, hd, hroot⟩ := Task_G1_1.rolle_root (P := -P) (a := Real.sqrt 3) (b := 2)
      (Real.sqrt_pos.mpr (by norm_num))
      (by
        have h : Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        have h4 : Real.sqrt 4 = 2 := by
          have h42 : (4 : ℝ) = 2 ^ 2 := by norm_num
          rw [h42, Real.sqrt_sq (by norm_num)]
        rwa [h4] at h)
      (Task_G1_1.H_sqrt_three hneg_ev1) (Task_G1_1.H_two hneg_ev0)
    rw [hpsi_neg, neg_eq_zero] at hroot
    refine ⟨4 - d ^ 2, ⟨?_, ?_⟩, hroot⟩
    · have hhi : d ^ 2 < 2 ^ 2 :=
        pow_lt_pow_left₀ hd.2 (le_of_lt (lt_trans (Real.sqrt_pos.mpr (by norm_num)) hd.1))
          (by norm_num)
      linarith
    · have hlo : (Real.sqrt 3) ^ 2 < d ^ 2 :=
        pow_lt_pow_left₀ hd.1 (Real.sqrt_nonneg 3) (by norm_num)
      rw [Real.sq_sqrt (by norm_num)] at hlo
      linarith
  · obtain ⟨d, hd, hroot⟩ := Task_G1_1.rolle_root (P := -P) (a := Real.sqrt 2) (b := Real.sqrt 3)
      (Real.sqrt_pos.mpr (by norm_num))
      (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
      (Task_G1_1.H_sqrt_two hneg_ev2) (Task_G1_1.H_sqrt_three hneg_ev1)
    rw [hpsi_neg, neg_eq_zero] at hroot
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

/-! ### Quintic factorization and four simple roots -/

/-- A real quintic with roots `u ∈ (0, 1)`, `1`, `v ∈ (1, 2)`, `2` and positive values
at `0` and `4` factors as `(z - 1)(z - 2)(z - u)(z - v)(k₅ z + g₀)` with `k₅ z + g₀ > 0`
on `[0, 4]`, and all four roots are simple. -/
private theorem quintic_factor {k0 k1 k2 k3 k4 k5 u v : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ z, f z = k0 + k1 * z + k2 * z ^ 2 + k3 * z ^ 3 + k4 * z ^ 4 + k5 * z ^ 5)
    (hf' : ∀ z, f' z = k1 + 2 * k2 * z + 3 * k3 * z ^ 2 + 4 * k4 * z ^ 3 + 5 * k5 * z ^ 4)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (1 : ℝ) 2)
    (h1 : f 1 = 0) (h2 : f 2 = 0) (hfu : f u = 0) (hfv : f v = 0)
    (hf0 : 0 < f 0) (hf4 : 0 < f 4) :
    ∃ g0 : ℝ,
      (∀ z, f z = (z - 1) * (z - 2) * (z - u) * (z - v) * (k5 * z + g0)) ∧
      (∀ z ∈ Set.Icc (0 : ℝ) 4, 0 < k5 * z + g0) ∧
      f' u ≠ 0 ∧ f' 1 ≠ 0 ∧ f' v ≠ 0 ∧ f' 2 ≠ 0 := by
  obtain ⟨hu0, hu1⟩ := hu
  obtain ⟨hv1, hv2⟩ := hv
  obtain ⟨g0, hg0⟩ : ∃ g, g = k4 + (3 + u + v) * k5 := ⟨_, rfl⟩
  obtain ⟨t1, ht1⟩ : ∃ t, t = k3 + 3 * k4 + 7 * k5 + (u + v) * g0 - u * v * k5 := ⟨_, rfl⟩
  obtain ⟨t0, ht0⟩ : ∃ t, t = k2 + 3 * k3 + 7 * k4 + 15 * k5 - u * v * g0 := ⟨_, rfl⟩
  obtain ⟨r1, hr1⟩ : ∃ r, r = k1 + 3 * k2 + 7 * k3 + 15 * k4 + 31 * k5 := ⟨_, rfl⟩
  obtain ⟨r0, hr0⟩ : ∃ r, r = k0 - 2 * k2 - 6 * k3 - 14 * k4 - 30 * k5 := ⟨_, rfl⟩
  have key : ∀ z, f z = (z - 1) * (z - 2) * (z - u) * (z - v) * (k5 * z + g0) +
      (z ^ 2 - 3 * z + 2) * (t1 * z + t0) + (r1 * z + r0) := by
    intro z
    rw [hf, ht1, ht0, hr1, hr0, hg0]
    ring
  have keyd : ∀ z, f' z =
      (z - 2) * (z - u) * (z - v) * (k5 * z + g0) +
        (z - 1) * (z - u) * (z - v) * (k5 * z + g0) +
        (z - 1) * (z - 2) * (z - v) * (k5 * z + g0) +
        (z - 1) * (z - 2) * (z - u) * (k5 * z + g0) +
        (z - 1) * (z - 2) * (z - u) * (z - v) * k5 +
      ((2 * z - 3) * (t1 * z + t0) + (z ^ 2 - 3 * z + 2) * t1 + r1) := by
    intro z
    rw [hf', ht1, ht0, hr1, hg0]
    ring
  have e1 : r1 + r0 = 0 := by linear_combination h1 - key 1
  have e2 : 2 * r1 + r0 = 0 := by linear_combination h2 - key 2
  have hr1z : r1 = 0 := by linarith
  have hr0z : r0 = 0 := by linarith
  have eu : (u ^ 2 - 3 * u + 2) * (t1 * u + t0) = 0 := by
    linear_combination hfu - key u - u * hr1z - hr0z
  have ev : (v ^ 2 - 3 * v + 2) * (t1 * v + t0) = 0 := by
    linear_combination hfv - key v - v * hr1z - hr0z
  have hu' : t1 * u + t0 = 0 :=
    (mul_eq_zero.mp eu).resolve_left (by nlinarith)
  have hv' : t1 * v + t0 = 0 :=
    (mul_eq_zero.mp ev).resolve_left (by nlinarith)
  have ht1z : t1 = 0 := by
    have : t1 * (u - v) = 0 := by linear_combination hu' - hv'
    exact (mul_eq_zero.mp this).resolve_right (by linarith)
  have ht0z : t0 = 0 := by rw [ht1z] at hu'; linarith
  have hfac : ∀ z, f z = (z - 1) * (z - 2) * (z - u) * (z - v) * (k5 * z + g0) := by
    intro z
    rw [key z, ht1z, ht0z, hr1z, hr0z]
    ring
  have hder : ∀ z, f' z =
      (z - 2) * (z - u) * (z - v) * (k5 * z + g0) +
        (z - 1) * (z - u) * (z - v) * (k5 * z + g0) +
        (z - 1) * (z - 2) * (z - v) * (k5 * z + g0) +
        (z - 1) * (z - 2) * (z - u) * (k5 * z + g0) +
        (z - 1) * (z - 2) * (z - u) * (z - v) * k5 := by
    intro z
    rw [keyd z, ht1z, ht0z, hr1z]
    ring
  have hg0pos : 0 < g0 := by
    have h0eq : f 0 = 2 * (u * v) * g0 := by rw [hfac 0]; ring
    have huv : 0 < u * v := mul_pos hu0 (by linarith)
    rw [h0eq] at hf0
    by_contra h
    push Not at h
    nlinarith
  have hL4pos : 0 < 4 * k5 + g0 := by
    have h4eq : f 4 = 6 * ((4 - u) * (4 - v)) * (4 * k5 + g0) := by rw [hfac 4]; ring
    have h4uv : 0 < (4 - u) * (4 - v) := mul_pos (by linarith) (by linarith)
    rw [h4eq] at hf4
    by_contra h
    push Not at h
    nlinarith
  have hLpos : ∀ z ∈ Set.Icc (0 : ℝ) 4, 0 < k5 * z + g0 := by
    intro z hz
    rcases eq_or_lt_of_le hz.1 with rfl | hz0
    · linarith
    · have hlin : 4 * (k5 * z + g0) = (4 - z) * g0 + z * (4 * k5 + g0) := by ring
      have hterm1 : 0 ≤ (4 - z) * g0 := mul_nonneg (by linarith [hz.2]) hg0pos.le
      have hterm2 : 0 < z * (4 * k5 + g0) := mul_pos hz0 hL4pos
      linarith
  refine ⟨g0, hfac, hLpos, ?_, ?_, ?_, ?_⟩
  · have hd : f' u = (u - 1) * (u - 2) * (u - v) * (k5 * u + g0) := by rw [hder u]; ring
    rw [hd]
    have hLu := hLpos u ⟨hu0.le, by linarith⟩
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith))
      hLu.ne'
  · have hd : f' 1 = (1 - 2) * (1 - u) * (1 - v) * (k5 * 1 + g0) := by rw [hder 1]; ring
    rw [hd]
    have hL1 := hLpos 1 ⟨by norm_num, by norm_num⟩
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by linarith)) (by linarith))
      hL1.ne'
  · have hd : f' v = (v - 1) * (v - 2) * (v - u) * (k5 * v + g0) := by rw [hder v]; ring
    rw [hd]
    have hLv := hLpos v ⟨by linarith, by linarith⟩
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith))
      hLv.ne'
  · have hd : f' 2 = (2 - 1) * (2 - u) * (2 - v) * (k5 * 2 + g0) := by rw [hder 2]; ring
    rw [hd]
    have hL2 := hLpos 2 ⟨by norm_num, by norm_num⟩
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by linarith)) (by linarith))
      hL2.ne'

private theorem negInterp_eval (s z : ℝ) : (negativeInterpolant s).eval z =
    negativeCoeff s 0 + negativeCoeff s 1 * z + negativeCoeff s 2 * z ^ 2 +
      negativeCoeff s 3 * z ^ 3 + negativeCoeff s 4 * z ^ 5 := by
  simp [negativeInterpolant, Fin.sum_univ_five]

private theorem negInterp_derivative_eval (s z : ℝ) :
    (negativeInterpolant s).derivative.eval z =
      negativeCoeff s 1 + 2 * negativeCoeff s 2 * z + 3 * negativeCoeff s 3 * z ^ 2 +
        5 * negativeCoeff s 4 * z ^ 4 := by
  simp [negativeInterpolant, Fin.sum_univ_five]
  ring

private theorem negInterp_derivative_derivative_eval (s z : ℝ) :
    (negativeInterpolant s).derivative.derivative.eval z =
      2 * negativeCoeff s 2 + 6 * negativeCoeff s 3 * z + 20 * negativeCoeff s 4 * z ^ 3 := by
  simp [negativeInterpolant, Fin.sum_univ_five]
  ring

private theorem psi_derivative_eval (s : ℝ) (P : Polynomial ℝ) (z : ℝ) :
    (psi s P).derivative.eval z =
      (s + 2) * P.derivative.eval z - 2 * (4 - z) * P.derivative.derivative.eval z := by
  simp [psi, derivative_mul]
  ring

/-- Factorization of `ψ_s(negativeInterpolant s)` for `-2 < s < 0`. -/
private theorem psi_negative_factor {s : ℝ} (hs : s ∈ Set.Ioo (-2 : ℝ) 0) :
    ∃ u ∈ Set.Ioo (0 : ℝ) 1, ∃ v ∈ Set.Ioo (1 : ℝ) 2, ∃ g0 : ℝ,
      (∀ z, (psi s (negativeInterpolant s)).eval z =
        (z - 1) * (z - 2) * (z - u) * (z - v) * (((s + 10) * negativeCoeff s 4) * z + g0)) ∧
      (∀ z ∈ Set.Icc (0 : ℝ) 4, 0 < ((s + 10) * negativeCoeff s 4) * z + g0) ∧
      (psi s (negativeInterpolant s)).derivative.eval u ≠ 0 ∧
      (psi s (negativeInterpolant s)).derivative.eval 1 ≠ 0 ∧
      (psi s (negativeInterpolant s)).derivative.eval v ≠ 0 ∧
      (psi s (negativeInterpolant s)).derivative.eval 2 ≠ 0 := by
  obtain ⟨hr1, hr2, ⟨u, hu, hru⟩, ⟨v, hv, hrv⟩⟩ := fourRolleRoots s
  have hf : ∀ z, (psi s (negativeInterpolant s)).eval z =
      (s * negativeCoeff s 0 - 8 * negativeCoeff s 1) +
        ((s + 2) * negativeCoeff s 1 - 16 * negativeCoeff s 2) * z +
        ((s + 4) * negativeCoeff s 2 - 24 * negativeCoeff s 3) * z ^ 2 +
        ((s + 6) * negativeCoeff s 3) * z ^ 3 +
        (-40 * negativeCoeff s 4) * z ^ 4 +
        ((s + 10) * negativeCoeff s 4) * z ^ 5 := by
    intro z
    rw [Task_G1_1.psi_eval, negInterp_eval, negInterp_derivative_eval]
    ring
  have hf' : ∀ z, (psi s (negativeInterpolant s)).derivative.eval z =
      ((s + 2) * negativeCoeff s 1 - 16 * negativeCoeff s 2) +
        2 * ((s + 4) * negativeCoeff s 2 - 24 * negativeCoeff s 3) * z +
        3 * ((s + 6) * negativeCoeff s 3) * z ^ 2 +
        4 * (-40 * negativeCoeff s 4) * z ^ 3 +
        5 * ((s + 10) * negativeCoeff s 4) * z ^ 4 := by
    intro z
    rw [psi_derivative_eval, negInterp_derivative_eval, negInterp_derivative_derivative_eval]
    ring
  have hf0 : 0 < (psi s (negativeInterpolant s)).eval 0 := DeltaPositive.proof s hs
  have hf4 : 0 < (psi s (negativeInterpolant s)).eval 4 := by
    rw [Task_G1_1.psi_eval]
    have hsimp : s * (negativeInterpolant s).eval 4 -
        2 * (4 - 4) * (negativeInterpolant s).derivative.eval 4 =
        s * (negativeInterpolant s).eval 4 := by ring
    rw [hsimp]
    exact mul_pos_of_neg_of_neg hs.2 (CoefficientsAndOrigin.proof s hs).2
  obtain ⟨g0, hfac, hLpos, hdu, hd1, hdv, hd2⟩ :=
    quintic_factor hf hf' hu hv hr1.eq_zero hr2.eq_zero hru.eq_zero hrv.eq_zero hf0 hf4
  exact ⟨u, hu, v, hv, g0, hfac, hLpos, hdu, hd1, hdv, hd2⟩

/-- For `-2 < s < 0`, `ψ_s(negativeInterpolant s)` has exactly four roots in `[0, 4]`,
all simple. -/
theorem fourSimpleRoots :
    ∀ s ∈ Set.Ioo (-2 : ℝ) 0, FourSimpleRoots (psi s (negativeInterpolant s)) := by
  intro s hs
  obtain ⟨u, hu, v, hv, g0, hfac, hLpos, hdu, hd1, hdv, hd2⟩ := psi_negative_factor hs
  refine ⟨u, hu, v, hv, fun z hz => ?_, fun z hz => ?_⟩
  · rw [IsRoot.def, hfac z]
    have hLz := (hLpos z hz).ne'
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · rcases mul_eq_zero.mp h with h | h
          · rcases mul_eq_zero.mp h with h | h
            · exact Or.inr (Or.inl (by linarith))
            · exact Or.inr (Or.inr (Or.inr (by linarith)))
          · exact Or.inl (by linarith)
        · exact Or.inr (Or.inr (Or.inl (by linarith)))
      · exact absurd h hLz
    · rintro (rfl | rfl | rfl | rfl) <;> ring
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption

/-! ### Monotonicity of the ratio and the pointwise lower bound -/

private theorem ratio_neg_of_eval {s : ℝ} {P : Polynomial ℝ} {t c : ℝ} (hc : 0 < c)
    (ht : 4 - t = c) (hP : P.eval t = -(c ^ (-s / 2))) : LowerOfRoots.ratio s P t = -1 := by
  unfold LowerOfRoots.ratio
  rw [hP, ht, neg_mul, ← Real.rpow_add hc, show -s / 2 + s / 2 = (0 : ℝ) by ring,
    Real.rpow_zero]

private theorem ratio_antitoneOn_lt_four {s : ℝ} {P : Polynomial ℝ} {a b : ℝ} (hb : b < 4)
    (hpos : ∀ x ∈ Set.Ioo a b, 0 < (psi s P).eval x) :
    AntitoneOn (LowerOfRoots.ratio s P) (Set.Icc a b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ?_ ?_ ?_
  · exact fun x hx =>
      (LowerOfRoots.hasDerivAt_ratio s P (hx.2.trans_lt hb)).continuousAt.continuousWithinAt
  · rw [interior_Icc]
    exact fun x hx =>
      (LowerOfRoots.hasDerivAt_ratio s P (hx.2.trans hb)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    rw [(LowerOfRoots.hasDerivAt_ratio s P (hx.2.trans hb)).deriv]
    have hp : 0 < (4 - x) ^ (s / 2 - 1) :=
      Real.rpow_pos_of_pos (by linarith [hx.2]) _
    nlinarith [hpos x hx]

private theorem ratio_monotoneOn_lt_four {s : ℝ} {P : Polynomial ℝ} {a b : ℝ} (hb : b < 4)
    (hneg : ∀ x ∈ Set.Ioo a b, (psi s P).eval x < 0) :
    MonotoneOn (LowerOfRoots.ratio s P) (Set.Icc a b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
  · exact fun x hx =>
      (LowerOfRoots.hasDerivAt_ratio s P (hx.2.trans_lt hb)).continuousAt.continuousWithinAt
  · rw [interior_Icc]
    exact fun x hx =>
      (LowerOfRoots.hasDerivAt_ratio s P (hx.2.trans hb)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    rw [(LowerOfRoots.hasDerivAt_ratio s P (hx.2.trans hb)).deriv]
    have hp : 0 < (4 - x) ^ (s / 2 - 1) :=
      Real.rpow_pos_of_pos (by linarith [hx.2]) _
    nlinarith [hneg x hx]

/-- For `-2 < s < 0`, `negativeInterpolant s` lies below `riesz s` on `(0, 2]`. -/
theorem pointwiseLower :
    ∀ s ∈ Set.Ioo (-2 : ℝ) 0,
      FivePointEnergy.TaskStatements.G1.PointwiseLower s (negativeInterpolant s) := by
  intro s hs
  obtain ⟨u, ⟨hu0, hu1⟩, v, ⟨hv1, hv2⟩, g0, hfac, hLpos, -, -, -, -⟩ := psi_negative_factor hs
  have m0 : (negativeInterpolant s).eval 2 = -((2 : ℝ) ^ (-s / 2)) := by
    simpa [matchingValue, rhs] using Matching.matching s (0 : Fin 5)
  have m1 : (negativeInterpolant s).eval 1 = -((3 : ℝ) ^ (-s / 2)) := by
    simpa [matchingValue, rhs] using Matching.matching s (1 : Fin 5)
  have m2 : (negativeInterpolant s).eval 0 = -((4 : ℝ) ^ (-s / 2)) := by
    simpa [matchingValue, rhs] using Matching.matching s (2 : Fin 5)
  have g_zero : LowerOfRoots.ratio s (negativeInterpolant s) 0 = -1 :=
    ratio_neg_of_eval (by norm_num) (by norm_num) m2
  have g_one : LowerOfRoots.ratio s (negativeInterpolant s) 1 = -1 :=
    ratio_neg_of_eval (by norm_num) (by norm_num) m1
  have g_two : LowerOfRoots.ratio s (negativeInterpolant s) 2 = -1 :=
    ratio_neg_of_eval (by norm_num) (by norm_num) m0
  -- Alternating signs of `ψ_s` on the five open intervals between `0, u, 1, v, 2, 4`.
  have pos1 : ∀ x ∈ Set.Ioo (0 : ℝ) u, 0 < (psi s (negativeInterpolant s)).eval x := by
    intro x hx
    rw [hfac x]
    have hLx := hLpos x ⟨hx.1.le, by linarith [hx.2]⟩
    have p1 : 0 < (x - 1) * (x - 2) := mul_pos_of_neg_of_neg (by linarith [hx.2]) (by linarith [hx.2])
    have p2 : (x - 1) * (x - 2) * (x - u) < 0 := mul_neg_of_pos_of_neg p1 (by linarith [hx.2])
    have p3 : 0 < (x - 1) * (x - 2) * (x - u) * (x - v) :=
      mul_pos_of_neg_of_neg p2 (by linarith [hx.2])
    exact mul_pos p3 hLx
  have neg2 : ∀ x ∈ Set.Ioo u 1, (psi s (negativeInterpolant s)).eval x < 0 := by
    intro x hx
    rw [hfac x]
    have hLx := hLpos x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have p1 : 0 < (x - 1) * (x - 2) := mul_pos_of_neg_of_neg (by linarith [hx.2]) (by linarith [hx.2])
    have p2 : 0 < (x - 1) * (x - 2) * (x - u) := mul_pos p1 (by linarith [hx.1])
    have p3 : (x - 1) * (x - 2) * (x - u) * (x - v) < 0 :=
      mul_neg_of_pos_of_neg p2 (by linarith [hx.2])
    exact mul_neg_of_neg_of_pos p3 hLx
  have pos3 : ∀ x ∈ Set.Ioo 1 v, 0 < (psi s (negativeInterpolant s)).eval x := by
    intro x hx
    rw [hfac x]
    have hLx := hLpos x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have p1 : (x - 1) * (x - 2) < 0 := mul_neg_of_pos_of_neg (by linarith [hx.1]) (by linarith [hx.2])
    have p2 : (x - 1) * (x - 2) * (x - u) < 0 := mul_neg_of_neg_of_pos p1 (by linarith [hx.1])
    have p3 : 0 < (x - 1) * (x - 2) * (x - u) * (x - v) :=
      mul_pos_of_neg_of_neg p2 (by linarith [hx.2])
    exact mul_pos p3 hLx
  have neg4 : ∀ x ∈ Set.Ioo v 2, (psi s (negativeInterpolant s)).eval x < 0 := by
    intro x hx
    rw [hfac x]
    have hLx := hLpos x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have p1 : (x - 1) * (x - 2) < 0 := mul_neg_of_pos_of_neg (by linarith [hx.1]) (by linarith [hx.2])
    have p2 : (x - 1) * (x - 2) * (x - u) < 0 := mul_neg_of_neg_of_pos p1 (by linarith [hx.1])
    have p3 : (x - 1) * (x - 2) * (x - u) * (x - v) < 0 :=
      mul_neg_of_neg_of_pos p2 (by linarith [hx.1])
    exact mul_neg_of_neg_of_pos p3 hLx
  have pos5 : ∀ x ∈ Set.Ioo (2 : ℝ) 4, 0 < (psi s (negativeInterpolant s)).eval x := by
    intro x hx
    rw [hfac x]
    have hLx := hLpos x ⟨by linarith [hx.1], hx.2.le⟩
    have p1 : 0 < (x - 1) * (x - 2) := mul_pos (by linarith [hx.1]) (by linarith [hx.1])
    have p2 : 0 < (x - 1) * (x - 2) * (x - u) := mul_pos p1 (by linarith [hx.1])
    have p3 : 0 < (x - 1) * (x - 2) * (x - u) * (x - v) := mul_pos p2 (by linarith [hx.1])
    exact mul_pos p3 hLx
  -- Hence `ratio s P ≤ -1` on `[0, 4)`.
  have gle : ∀ t ∈ Set.Ico (0 : ℝ) 4, LowerOfRoots.ratio s (negativeInterpolant s) t ≤ -1 := by
    intro t ⟨ht0, ht4⟩
    rcases le_total t u with htu | htu
    · have h := ratio_antitoneOn_lt_four (by linarith) pos1 ⟨le_rfl, hu0.le⟩ ⟨ht0, htu⟩ ht0
      rwa [g_zero] at h
    rcases le_total t 1 with ht1 | ht1
    · have h := ratio_monotoneOn_lt_four (by norm_num) neg2 ⟨htu, ht1⟩ ⟨hu1.le, le_rfl⟩ ht1
      rwa [g_one] at h
    rcases le_total t v with htv | htv
    · have h := ratio_antitoneOn_lt_four (by linarith) pos3 ⟨le_rfl, hv1.le⟩ ⟨ht1, htv⟩ ht1
      rwa [g_one] at h
    rcases le_total t 2 with ht2 | ht2
    · have h := ratio_monotoneOn_lt_four (by norm_num) neg4 ⟨htv, ht2⟩ ⟨hv2.le, le_rfl⟩ ht2
      rwa [g_two] at h
    · have h := ratio_antitoneOn_lt_four ht4
        (fun x hx => pos5 x ⟨hx.1, hx.2.trans ht4⟩) ⟨le_rfl, ht2⟩ ⟨ht2, le_rfl⟩ ht2
      rwa [g_two] at h
  -- Convert back to the chord variable: `P(4 - r²) ≤ -(r²)^(-s/2) = riesz s (r²)`.
  intro r ⟨hr0, hr2⟩
  have hr2' : 0 < r ^ 2 := by positivity
  have ht : 4 - r ^ 2 ∈ Set.Ico (0 : ℝ) 4 := ⟨by nlinarith, by linarith⟩
  have h := gle _ ht
  unfold LowerOfRoots.ratio at h
  rw [sub_sub_cancel] at h
  have hpow : 0 < (r ^ 2) ^ (-s / 2) := Real.rpow_pos_of_pos hr2' _
  have hmul : (negativeInterpolant s).eval (4 - r ^ 2) * (r ^ 2) ^ (s / 2) * (r ^ 2) ^ (-s / 2) ≤
      -1 * (r ^ 2) ^ (-s / 2) := mul_le_mul_of_nonneg_right h hpow.le
  have hcancel : (r ^ 2) ^ (s / 2) * (r ^ 2) ^ (-s / 2) = 1 := by
    rw [← Real.rpow_add hr2', show s / 2 + -s / 2 = (0 : ℝ) by ring, Real.rpow_zero]
  have hle : (negativeInterpolant s).eval (4 - r ^ 2) ≤ -((r ^ 2) ^ (-s / 2)) := by
    rw [mul_assoc, hcancel, mul_one] at hmul
    linarith
  rw [riesz, ite_eq_right (not_lt.mpr hs.2.le), ite_eq_left hs.2]
  exact hle

/-! ### Unconditional certificate and conditional assembly of `G1_N` -/

/-- The complete `G1_N.certificate` field, proved unconditionally for `-2 < s < 0`. -/
theorem certificate : ∀ s ∈ Set.Ioo (-2 : ℝ) 0,
    FivePointEnergy.TaskStatements.G1.Matching (-1) s (negativeInterpolant s) ∧
    (∀ i : Fin 4, 0 < negativeCoeff s i.succ) ∧
    0 < (psi s (negativeInterpolant s)).eval 0 ∧ (negativeInterpolant s).eval 4 < 0 ∧
    FourSimpleRoots (psi s (negativeInterpolant s)) ∧
    FivePointEnergy.TaskStatements.G1.PointwiseLower s (negativeInterpolant s) := by
  intro s hs
  have hc := CoefficientsAndOrigin.proof s hs
  exact ⟨Matching.matching s, hc.1, DeltaPositive.proof s hs, hc.2,
    fourSimpleRoots s hs, pointwiseLower s hs⟩

/-- Complete conditional delivery of `G1_N`, depending only on `TumanovMinimum` (G1-10). -/
theorem proof_of_tumanov (hT : TumanovMinimum) : G1_N :=
  EnergyComparison.assemble hT fourSimpleRoots pointwiseLower

end FivePointEnergy.Tasks.G1.Task_G1_N.PointwiseLower
