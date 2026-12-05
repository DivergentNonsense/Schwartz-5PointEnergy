module

public import FivePointEnergy.TaskStatements.G1
public import FivePointEnergy.Tasks.G1.Task_G1_1
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # G1-3: the four simple roots in Case 1 (Schwartz v4, §§4.4–4.5)

The four-simple-roots half of the `caseOne` field of `TaskStatements.G1.G1_3`: for `0 < s ≤ 6`
the Case 1 polynomial `ψ_s = sP_s − 2(4 − t)P_s'`, with `P_s = c₀ + c₁t + c₂t² + c₃t⁴ + c₄t⁶`,
has exactly the roots `u, 1, v, 2` in `[0, 4]`, all simple. The pointwise bound of `caseOne`
then follows from the `lowerOfRoots` field and the matching conditions of G1-1.

* G1-1 gives the roots `u ∈ (0, 1)`, `1`, `v ∈ (1, 2)`, `2`. Dividing by `(t − 1)(t − 2)` and by
  `(t − u)(t − v)`, the remainders vanish and
  `ψ_s(t) = (t − 1)(t − 2)(t − u)(t − v)(k₆t² + g₁t + g₀)` with `k₆ = (s + 12)c₄`,
  `g₁ = c₄((s + 12)(u + v + 3) − 48)` and `2uv · g₀ = ψ_s(0)` (`sextic_roots`). When `c₄ > 0`
  and `ψ_s(0) > 0`, the quadratic factor is positive on `[0, ∞)`, so there is no further root and
  the product rule shows that the four roots are simple.
* The two positivity facts belong to G1-2 and are proved here on `(0, 6]`. With `x = s/2`,
  `a = log 2` and `b = log (3/2)` one has `792 c₄ = 2^{-x} g(x)` and `11 ψ_s(0) = 2^{-x} k(x)`,
  where `g` and `k` are combinations of `1, x, e^{-bx}, xe^{-bx}, e^{-ax}, xe^{-ax}` (`lin2`).
  Both vanish at `0`, have positive slope there and are convex on `[0, 3]`
  (`pos_of_second_deriv`). Convexity uses `e^y ≥ 1 + y` for `g` and `e^y(2 − y) ≥ 2 + y`
  (`y ≤ 0`) for `k`, together with the nine-digit bounds of `log 2` and the series bound of
  `log (3/4)`.
-/

@[expose] public section

noncomputable section

open Polynomial Real

namespace FivePointEnergy.Tasks.G1.Task_G1_3.CaseOne

open FivePointEnergy.TaskStatements.G1

/-! ### A sextic with the four Rolle roots -/

/-- A real sextic with roots `u, 1, v, 2`, positive leading coefficient, positive constant term
and `k₅ + (3 + u + v) k₆ > 0` has no other root in `[0, ∞)`, and the four roots are simple. -/
theorem sextic_roots {k0 k1 k2 k3 k4 k5 k6 u v : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ z, f z = k0 + k1 * z + k2 * z ^ 2 + k3 * z ^ 3 + k4 * z ^ 4 + k5 * z ^ 5 + k6 * z ^ 6)
    (hf' : ∀ z, f' z = k1 + 2 * k2 * z + 3 * k3 * z ^ 2 + 4 * k4 * z ^ 3 + 5 * k5 * z ^ 4 +
      6 * k6 * z ^ 5)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (1 : ℝ) 2)
    (h1 : f 1 = 0) (h2 : f 2 = 0) (hfu : f u = 0) (hfv : f v = 0)
    (hk6 : 0 < k6) (hk5 : 0 < k5 + (3 + u + v) * k6) (hk0 : 0 < k0) :
    (∀ z, 0 ≤ z → (f z = 0 ↔ z = u ∨ z = 1 ∨ z = v ∨ z = 2)) ∧
      f' u ≠ 0 ∧ f' 1 ≠ 0 ∧ f' v ≠ 0 ∧ f' 2 ≠ 0 := by
  obtain ⟨hu0, hu1⟩ := hu
  obtain ⟨hv1, hv2⟩ := hv
  -- Division by `(z - 1)(z - 2)` and then by `(z - u)(z - v)`; `ρ` and `τ` are the remainders.
  obtain ⟨g1, hg1⟩ : ∃ g, g = k5 + (3 + u + v) * k6 := ⟨_, rfl⟩
  obtain ⟨g0, hg0⟩ : ∃ g, g = k4 + 3 * k5 + 7 * k6 + (u + v) * g1 - u * v * k6 := ⟨_, rfl⟩
  obtain ⟨t1, ht1⟩ : ∃ t, t = k3 + 3 * k4 + 7 * k5 + 15 * k6 + (u + v) * g0 - u * v * g1 :=
    ⟨_, rfl⟩
  obtain ⟨t0, ht0⟩ : ∃ t, t = k2 + 3 * k3 + 7 * k4 + 15 * k5 + 31 * k6 - u * v * g0 := ⟨_, rfl⟩
  obtain ⟨r1, hr1⟩ : ∃ r, r = k1 + 3 * k2 + 7 * k3 + 15 * k4 + 31 * k5 + 63 * k6 := ⟨_, rfl⟩
  obtain ⟨r0, hr0⟩ : ∃ r, r = k0 - 2 * k2 - 6 * k3 - 14 * k4 - 30 * k5 - 62 * k6 := ⟨_, rfl⟩
  have key : ∀ z, f z = (z - 1) * (z - 2) * (z - u) * (z - v) * (k6 * z ^ 2 + g1 * z + g0) +
      (z ^ 2 - 3 * z + 2) * (t1 * z + t0) + (r1 * z + r0) := by
    intro z
    rw [hf, ht1, ht0, hr1, hr0, hg0, hg1]
    ring
  have keyd : ∀ z, f' z =
      (z - 2) * (z - u) * (z - v) * (k6 * z ^ 2 + g1 * z + g0) +
        (z - 1) * (z - u) * (z - v) * (k6 * z ^ 2 + g1 * z + g0) +
        (z - 1) * (z - 2) * (z - v) * (k6 * z ^ 2 + g1 * z + g0) +
        (z - 1) * (z - 2) * (z - u) * (k6 * z ^ 2 + g1 * z + g0) +
        (z - 1) * (z - 2) * (z - u) * (z - v) * (2 * k6 * z + g1) +
      ((2 * z - 3) * (t1 * z + t0) + (z ^ 2 - 3 * z + 2) * t1 + r1) := by
    intro z
    rw [hf', ht1, ht0, hr1, hg0, hg1]
    ring
  -- The remainders vanish.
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
  -- The quadratic factor is positive on `[0, ∞)`.
  have hg0pos : 0 < g0 := by
    have hk0g : k0 = 2 * (u * v) * g0 := by
      rw [hr0] at hr0z
      rw [ht0] at ht0z
      linear_combination hr0z + 2 * ht0z
    have huv : 0 < u * v := mul_pos hu0 (by linarith)
    rw [hk0g] at hk0
    by_contra h
    push Not at h
    nlinarith
  have hg1pos : 0 < g1 := hg1 ▸ hk5
  have hgam : ∀ z, 0 ≤ z → 0 < k6 * z ^ 2 + g1 * z + g0 := fun z hz => by positivity
  have hfac : ∀ z, f z = (z - 1) * (z - 2) * (z - u) * (z - v) * (k6 * z ^ 2 + g1 * z + g0) := by
    intro z
    rw [key z, ht1z, ht0z, hr1z, hr0z]
    ring
  have hder : ∀ z, f' z =
      (z - 2) * (z - u) * (z - v) * (k6 * z ^ 2 + g1 * z + g0) +
        (z - 1) * (z - u) * (z - v) * (k6 * z ^ 2 + g1 * z + g0) +
        (z - 1) * (z - 2) * (z - v) * (k6 * z ^ 2 + g1 * z + g0) +
        (z - 1) * (z - 2) * (z - u) * (k6 * z ^ 2 + g1 * z + g0) +
        (z - 1) * (z - 2) * (z - u) * (z - v) * (2 * k6 * z + g1) := by
    intro z
    rw [keyd z, ht1z, ht0z, hr1z]
    ring
  refine ⟨fun z hz => ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfac z]
    have hg := (hgam z hz).ne'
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
      · exact absurd h hg
    · rintro (rfl | rfl | rfl | rfl) <;> ring
  · have hd : f' u = (u - 1) * (u - 2) * (u - v) * (k6 * u ^ 2 + g1 * u + g0) := by
      rw [hder u]; ring
    rw [hd]
    have := hgam u hu0.le
    have h1' : u - 1 ≠ 0 := by linarith
    have h2' : u - 2 ≠ 0 := by linarith
    have h3' : u - v ≠ 0 := by linarith
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1' h2') h3') this.ne'
  · have hd : f' 1 = (1 - 2) * (1 - u) * (1 - v) * (k6 * 1 ^ 2 + g1 * 1 + g0) := by
      rw [hder 1]; ring
    rw [hd]
    have := hgam 1 zero_le_one
    have h2' : (1 : ℝ) - u ≠ 0 := by linarith
    have h3' : (1 : ℝ) - v ≠ 0 := by linarith
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h2') h3') this.ne'
  · have hd : f' v = (v - 1) * (v - 2) * (v - u) * (k6 * v ^ 2 + g1 * v + g0) := by
      rw [hder v]; ring
    rw [hd]
    have := hgam v (by linarith)
    have h1' : v - 1 ≠ 0 := by linarith
    have h2' : v - 2 ≠ 0 := by linarith
    have h3' : v - u ≠ 0 := by linarith
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1' h2') h3') this.ne'
  · have hd : f' 2 = (2 - 1) * (2 - u) * (2 - v) * (k6 * 2 ^ 2 + g1 * 2 + g0) := by
      rw [hder 2]; ring
    rw [hd]
    have := hgam 2 zero_le_two
    have h2' : (2 : ℝ) - u ≠ 0 := by linarith
    have h3' : (2 : ℝ) - v ≠ 0 := by linarith
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h2') h3') this.ne'

/-! ### The Case 1 interpolant and `ψ_s` in the monomial basis -/

/-- `P_s = c₀ + c₁ t + c₂ t² + c₃ t⁴ + c₄ t⁶`. -/
theorem interpolant_eval (s z : ℝ) : (interpolant .low s).eval z =
    coeff .low s 0 + coeff .low s 1 * z + coeff .low s 2 * z ^ 2 + coeff .low s 3 * z ^ 4 +
      coeff .low s 4 * z ^ 6 := by
  simp [interpolant, Case.basis, Fin.sum_univ_five]

theorem interpolant_derivative_eval (s z : ℝ) : (interpolant .low s).derivative.eval z =
    coeff .low s 1 + 2 * coeff .low s 2 * z + 4 * coeff .low s 3 * z ^ 3 +
      6 * coeff .low s 4 * z ^ 5 := by
  simp [interpolant, Case.basis, Fin.sum_univ_five]
  ring

theorem interpolant_derivative_derivative_eval (s z : ℝ) :
    (interpolant .low s).derivative.derivative.eval z =
      2 * coeff .low s 2 + 12 * coeff .low s 3 * z ^ 2 + 30 * coeff .low s 4 * z ^ 4 := by
  simp [interpolant, Case.basis, Fin.sum_univ_five]
  ring

theorem psi_derivative_eval (s : ℝ) (P : Polynomial ℝ) (z : ℝ) :
    (psi s P).derivative.eval z =
      (s + 2) * P.derivative.eval z - 2 * (4 - z) * P.derivative.derivative.eval z := by
  simp [psi, derivative_mul]
  ring

/-! ### Positivity from the value, slope and convexity at the left end -/

/-- `f(0) = 0`, `f'(0) > 0` and `f'' > 0` on `[0, T]` give `f > 0` on `(0, T]`. -/
theorem pos_of_second_deriv {f f' f'' : ℝ → ℝ} {T : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (h0 : f 0 = 0) (h1 : 0 < f' 0) (h2 : ∀ x ∈ Set.Icc 0 T, 0 < f'' x) :
    ∀ x ∈ Set.Ioc 0 T, 0 < f x := by
  have hmono' : StrictMonoOn f' (Set.Icc 0 T) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 T)
      (fun x _ => (hf' x).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        rw [(hf' x).deriv]
        exact h2 x (Set.Ioo_subset_Icc_self hx))
  have hpos' : ∀ x ∈ Set.Icc 0 T, 0 < f' x := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with h | h
    · rw [← h]; exact h1
    · exact h1.trans (hmono' ⟨le_rfl, hx.1.trans hx.2⟩ hx h)
  have hmono : StrictMonoOn f (Set.Icc 0 T) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 T)
      (fun x _ => (hf x).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        rw [(hf x).deriv]
        exact hpos' x (Set.Ioo_subset_Icc_self hx))
  intro x hx
  rw [← h0]
  exact hmono ⟨le_rfl, hx.1.le.trans hx.2⟩ ⟨hx.1.le, hx.2⟩ hx.1

/-- `α₀ + α₁ x + (β₀ + β₁ x) e^{-b x} + (γ₀ + γ₁ x) e^{-a x}`. -/
def lin2 (α0 α1 β0 β1 γ0 γ1 a b x : ℝ) : ℝ :=
  α0 + α1 * x + (β0 + β1 * x) * exp (-(b * x)) + (γ0 + γ1 * x) * exp (-(a * x))

theorem hasDerivAt_lin2 (α0 α1 β0 β1 γ0 γ1 a b x : ℝ) :
    HasDerivAt (lin2 α0 α1 β0 β1 γ0 γ1 a b)
      (lin2 α1 0 (β1 - b * β0) (-(b * β1)) (γ1 - a * γ0) (-(a * γ1)) a b x) x := by
  have hE (c : ℝ) : HasDerivAt (fun x => exp (-(c * x))) (exp (-(c * x)) * -(c * 1)) x :=
    ((hasDerivAt_id' x).const_mul c).neg.exp
  have hl (p q : ℝ) : HasDerivAt (fun x : ℝ => p + q * x) (q * 1) x :=
    ((hasDerivAt_id' x).const_mul q).const_add p
  have := ((hl α0 α1).add ((hl β0 β1).mul (hE b))).add ((hl γ0 γ1).mul (hE a))
  unfold lin2
  convert this using 1
  ring

/-- `2 + y ≤ e^y (2 - y)` for `y ≤ 0`. -/
theorem two_add_le_exp_mul {y : ℝ} (hy : y ≤ 0) : 2 + y ≤ exp y * (2 - y) := by
  let φ : ℝ → ℝ := fun y => exp y * (2 - y) - (2 + y)
  have hφ : ∀ y, HasDerivAt φ (exp y * (1 - y) - 1) y := by
    intro y
    have := ((hasDerivAt_exp y).mul ((hasDerivAt_const y (2 : ℝ)).sub (hasDerivAt_id' y))).sub
      ((hasDerivAt_const y (2 : ℝ)).add (hasDerivAt_id' y))
    convert this using 1
    simp only [Pi.sub_apply]
    ring
  have hanti : Antitone φ := antitone_of_deriv_nonpos (fun y => (hφ y).differentiableAt)
    (fun y => by
      rw [(hφ y).deriv]
      have h1 : 1 - y ≤ exp (-y) := by linarith [add_one_le_exp (-y)]
      have h2 : exp y * (1 - y) ≤ exp y * exp (-y) :=
        mul_le_mul_of_nonneg_left h1 (exp_pos y).le
      rw [← exp_add, add_neg_cancel, exp_zero] at h2
      linarith)
  have h := hanti hy
  simp only [φ, exp_zero] at h
  linarith

/-! ### Numerical constants -/

theorem log_two_bounds : 0.6931471803 < log 2 ∧ log 2 < 0.6931471808 :=
  ⟨log_two_gt_d9, log_two_lt_d9⟩

/-- `log (3/4)` from eight terms of the series of `log (1 - x)` at `x = 1/4`. -/
theorem log_three_quarters_bounds : -0.28769 < log (3 / 4) ∧ log (3 / 4) < -0.28767 := by
  have h := abs_log_sub_add_sum_range_le (x := (1 / 4 : ℝ)) (by norm_num [abs_of_pos]) 8
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  obtain ⟨h1, h2⟩ := abs_le.mp h
  norm_num at h1 h2
  constructor <;> linarith

theorem log_three_halves_eq : log (3 / 2) = log 2 + log (3 / 4) := by
  rw [← log_mul (by norm_num) (by norm_num)]
  norm_num

/-! ### `c₄ > 0` and `ψ_s(0) > 0` on `(0, 6]` -/

/-- Bounds for `a = log 2` and `b - a = log (3/4)`, where `b = log (3/2)`. -/
def Bounds (a b : ℝ) : Prop :=
  0.6931471803 < a ∧ a < 0.6931471808 ∧ -0.28769 < b - a ∧ b - a < -0.28767

theorem bounds_logs : Bounds (log 2) (log (3 / 2)) := by
  obtain ⟨h1, h2⟩ := log_two_bounds
  obtain ⟨h3, h4⟩ := log_three_quarters_bounds
  rw [log_three_halves_eq]
  exact ⟨h1, h2, by linarith, by linarith⟩

/-- `2^{s/2} · 792 c₄` as a function of `x = s/2` is positive on `(0, 3]`. -/
theorem gA_pos {a b : ℝ} (h : Bounds a b) :
    ∀ x ∈ Set.Ioc (0 : ℝ) 3, 0 < lin2 (-66) 12 48 20 18 0 a b x := by
  obtain ⟨ha1, ha2, hm1, hm2⟩ := h
  have hb1 : 0.4054571803 < b := by linarith
  have hb2 : b < 0.4054771808 := by linarith
  refine pos_of_second_deriv (hasDerivAt_lin2 _ _ _ _ _ _ a b)
    (hasDerivAt_lin2 _ _ _ _ _ _ a b) ?_ ?_ ?_
  · simp only [lin2]; norm_num
  · simp only [lin2]; norm_num; linarith
  · intro x hx
    obtain ⟨hx0, -⟩ := hx
    simp only [lin2]
    have hF : exp (-(a * x)) = exp (-(b * x)) * exp ((b - a) * x) := by
      rw [← exp_add]; ring_nf
    have hm : (b - a) * x + 1 ≤ exp ((b - a) * x) := add_one_le_exp _
    have hE := exp_pos (-(b * x))
    have hasq : 0.6931471803 ^ 2 < a ^ 2 := by nlinarith
    have hasq' : a ^ 2 < 0.6931471808 ^ 2 := by nlinarith
    have hbsq : 0.4054571803 ^ 2 < b ^ 2 := by nlinarith
    have c1 : 0 < 48 * b ^ 2 - 40 * b + 18 * a ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hb2.le)
        (by linarith : (0 : ℝ) ≤ 40 - 48 * (b + 0.4054771808))]
    have c2 : 0 ≤ 20 * b ^ 2 + 18 * a ^ 2 * (b - a) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hasq'.le) (by linarith : (0 : ℝ) ≤ a - b)]
    have hq : 0 < (48 * b ^ 2 - 40 * b + 20 * b ^ 2 * x) + 18 * a ^ 2 * ((b - a) * x + 1) := by
      nlinarith [mul_nonneg hx0 c2]
    have hmul := mul_le_mul_of_nonneg_left hm
      (by positivity : (0 : ℝ) ≤ 18 * a ^ 2 * exp (-(b * x)))
    rw [hF]
    nlinarith [mul_pos hE hq]

/-- The coefficients of `Qd(x) = c₀ + c₁ x + c₂ x²`, the Padé lower bound for `k''`. -/
theorem kB_coeffs {a b : ℝ} (h : Bounds a b) :
    0.66 < 2 * ((-128 * b - 128 * b ^ 2) + (216 * a ^ 2 - 44 * a)) ∧
    0.1 < 2 * (64 * b ^ 2) + 2 * (22 * a ^ 2) +
      (b - a) * ((216 * a ^ 2 - 44 * a) - (-128 * b - 128 * b ^ 2)) ∧
    -0.015 < (b - a) * (22 * a ^ 2 - 64 * b ^ 2) := by
  obtain ⟨ha1, ha2, hm1, hm2⟩ := h
  have hb1 : 0.4054571803 < b := by linarith
  have hb2 : b < 0.4054771808 := by linarith
  have hasq : 0.6931471803 ^ 2 < a ^ 2 := by nlinarith
  have hasq' : a ^ 2 < 0.6931471808 ^ 2 := by nlinarith
  have hbsq : 0.4054571803 ^ 2 < b ^ 2 := by nlinarith
  have hbsq' : b ^ 2 < 0.4054771808 ^ 2 := by nlinarith
  have hP0 : 0 ≤ (216 * a ^ 2 - 44 * a) - (-128 * b - 128 * b ^ 2) := by linarith
  have hP1 : (216 * a ^ 2 - 44 * a) - (-128 * b - 128 * b ^ 2) ≤ 146.2252 := by linarith
  have hR0 : 0 ≤ 22 * a ^ 2 - 64 * b ^ 2 := by linarith
  have hR1 : 22 * a ^ 2 - 64 * b ^ 2 ≤ 0.04866 := by linarith
  refine ⟨by linarith, ?_, ?_⟩
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ b - a + 0.28769) hP0]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ b - a + 0.28769) hR0]

theorem kB_quad {a b x : ℝ} (h : Bounds a b) (hx0 : 0 ≤ x) (hx3 : x ≤ 3) :
    0 < ((-128 * b - 128 * b ^ 2) + 64 * b ^ 2 * x) * (2 - (b - a) * x) +
      ((216 * a ^ 2 - 44 * a) + 22 * a ^ 2 * x) * (2 + (b - a) * x) := by
  obtain ⟨c0, c1, c2⟩ := kB_coeffs h
  nlinarith [mul_nonneg hx0 (by linarith : (0 : ℝ) ≤ 2 * (64 * b ^ 2) + 2 * (22 * a ^ 2) +
      (b - a) * ((216 * a ^ 2 - 44 * a) - (-128 * b - 128 * b ^ 2)) - 0.1),
    mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ (b - a) * (22 * a ^ 2 - 64 * b ^ 2) + 0.015),
    mul_le_mul_of_nonneg_left hx3 hx0]

/-- `2^{s/2} · 11 ψ_s(0)` as a function of `x = s/2` is positive on `(0, 3]`. -/
theorem kB_pos {a b : ℝ} (h : Bounds a b) :
    ∀ x ∈ Set.Ioc (0 : ℝ) 3, 0 < lin2 (-88) 12 (-128) 64 216 22 a b x := by
  have hb : Bounds a b := h
  obtain ⟨ha1, ha2, hm1, hm2⟩ := h
  refine pos_of_second_deriv (hasDerivAt_lin2 _ _ _ _ _ _ a b)
    (hasDerivAt_lin2 _ _ _ _ _ _ a b) ?_ ?_ ?_
  · simp only [lin2]; norm_num
  · simp only [lin2]; norm_num; linarith
  · intro x hx
    obtain ⟨hx0, hx3⟩ := hx
    simp only [lin2]
    have hF : exp (-(a * x)) = exp (-(b * x)) * exp ((b - a) * x) := by
      rw [← exp_add]; ring_nf
    have hμx : (b - a) * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hx0
    have hpade := two_add_le_exp_mul hμx
    have hE := exp_pos (-(b * x))
    have hB : 0 < (216 * a ^ 2 - 44 * a) + 22 * a ^ 2 * x := by nlinarith
    have hQ := kB_quad hb hx0 hx3
    have h2μ : 0 < 2 - (b - a) * x := by linarith
    have hmul := mul_le_mul_of_nonneg_left hpade (mul_nonneg hE.le hB.le)
    rw [hF, ← mul_pos_iff_of_pos_right h2μ]
    nlinarith [mul_pos hE hQ]

/-! ### The Case 1 coefficients through `x = s/2` -/

theorem rpow_two_eq (s : ℝ) : (2 : ℝ) ^ (-s / 2) = exp (-(log 2 * (s / 2))) := by
  rw [rpow_def_of_pos (by norm_num)]
  congr 1
  ring

theorem rpow_three_eq (s : ℝ) :
    (3 : ℝ) ^ (-s / 2) = exp (-(log 2 * (s / 2))) * exp (-(log (3 / 2) * (s / 2))) := by
  rw [rpow_def_of_pos (by norm_num), ← exp_add]
  congr 1
  have : log 3 = log 2 + log (3 / 2) := by
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [this]
  ring

theorem rpow_four_eq (s : ℝ) : (4 : ℝ) ^ (-s / 2) = exp (-(log 2 * (s / 2))) ^ 2 := by
  rw [rpow_def_of_pos (by norm_num), sq, ← exp_add]
  congr 1
  have : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    push_cast
    ring
  rw [this]
  ring

theorem coeff_low_zero (s : ℝ) : coeff .low s 0 = (4 : ℝ) ^ (-s / 2) := by
  simp [coeff, rhs, Case.inverseRows, Case.matrixScale, Fin.sum_univ_five]

theorem coeff_low_one (s : ℝ) : coeff .low s 1 =
    (792 * (2 : ℝ) ^ (-s / 2) + 1152 * (3 : ℝ) ^ (-s / 2) - 1944 * (4 : ℝ) ^ (-s / 2) -
      54 * (s * (2 : ℝ) ^ (-s / 2)) - 288 * (s * (3 : ℝ) ^ (-s / 2))) / 792 := by
  simp [coeff, rhs, Case.inverseRows, Case.matrixScale, Fin.sum_univ_five]
  ring

theorem coeff_low_four (s : ℝ) : coeff .low s 4 =
    (-66 * (2 : ℝ) ^ (-s / 2) + 48 * (3 : ℝ) ^ (-s / 2) + 18 * (4 : ℝ) ^ (-s / 2) +
      6 * (s * (2 : ℝ) ^ (-s / 2)) + 10 * (s * (3 : ℝ) ^ (-s / 2))) / 792 := by
  simp [coeff, rhs, Case.inverseRows, Case.matrixScale, Fin.sum_univ_five]

/-- `792 c₄ = 2^{-s/2} · g(s/2)`. -/
theorem coeff_four_eq (s : ℝ) : coeff .low s 4 =
    exp (-(log 2 * (s / 2))) * lin2 (-66) 12 48 20 18 0 (log 2) (log (3 / 2)) (s / 2) / 792 := by
  rw [coeff_low_four, rpow_two_eq, rpow_three_eq, rpow_four_eq]
  simp only [lin2]
  ring

/-- `11 ψ_s(0) = 2^{-s/2} · k(s/2)`. -/
theorem psi_zero_eq (s : ℝ) : (psi s (interpolant .low s)).eval 0 =
    exp (-(log 2 * (s / 2))) *
      lin2 (-88) 12 (-128) 64 216 22 (log 2) (log (3 / 2)) (s / 2) / 11 := by
  rw [Task_G1_1.psi_eval, interpolant_eval, interpolant_derivative_eval, coeff_low_zero,
    coeff_low_one, rpow_two_eq, rpow_three_eq, rpow_four_eq]
  simp only [lin2]
  ring

/-- The last Case 1 coefficient is positive on `(0, 6]` (part of G1-2's `positive`). -/
theorem coeff_four_pos {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 6) : 0 < coeff .low s 4 := by
  rw [coeff_four_eq]
  have := gA_pos bounds_logs (s / 2) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  exact div_pos (mul_pos (exp_pos _) this) (by norm_num)

/-- `ψ_s(0) > 0` on `(0, 6]` (the first half of G1-2's `endpoints`). -/
theorem psi_zero_pos {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 6) :
    0 < (psi s (interpolant .low s)).eval 0 := by
  rw [psi_zero_eq]
  have := kB_pos bounds_logs (s / 2) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  exact div_pos (mul_pos (exp_pos _) this) (by norm_num)

/-! ### Case 1 of Lemma 4.6 -/

/-- For `0 < s ≤ 6` the Case 1 polynomial `ψ_s` has exactly the four Rolle roots `u, 1, v, 2`
in `[0, 4]`, all simple. -/
theorem fourSimpleRoots :
    ∀ s ∈ Case.low.interval, FourSimpleRoots (psi s (interpolant .low s)) := by
  intro s hs
  have hs' : s ∈ Set.Ioc (0 : ℝ) 6 := hs
  obtain ⟨hr1, hr2, ⟨u, hu, hru⟩, ⟨v, hv, hrv⟩⟩ := Task_G1_1.roots_field .low s
  have hc4 := coeff_four_pos hs'
  have hψ0 := psi_zero_pos hs'
  have hf : ∀ z, (psi s (interpolant .low s)).eval z =
      (s * coeff .low s 0 - 8 * coeff .low s 1) +
        ((s + 2) * coeff .low s 1 - 16 * coeff .low s 2) * z +
        ((s + 4) * coeff .low s 2) * z ^ 2 + (-32 * coeff .low s 3) * z ^ 3 +
        ((s + 8) * coeff .low s 3) * z ^ 4 + (-48 * coeff .low s 4) * z ^ 5 +
        ((s + 12) * coeff .low s 4) * z ^ 6 := by
    intro z
    rw [Task_G1_1.psi_eval, interpolant_eval, interpolant_derivative_eval]
    ring
  have hf' : ∀ z, (psi s (interpolant .low s)).derivative.eval z =
      ((s + 2) * coeff .low s 1 - 16 * coeff .low s 2) +
        2 * ((s + 4) * coeff .low s 2) * z + 3 * (-32 * coeff .low s 3) * z ^ 2 +
        4 * ((s + 8) * coeff .low s 3) * z ^ 3 + 5 * (-48 * coeff .low s 4) * z ^ 4 +
        6 * ((s + 12) * coeff .low s 4) * z ^ 5 := by
    intro z
    rw [psi_derivative_eval, interpolant_derivative_eval, interpolant_derivative_derivative_eval]
    ring
  have hk0 : 0 < s * coeff .low s 0 - 8 * coeff .low s 1 := by
    have h0 := hf 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h0
    linarith
  have hk6 : 0 < (s + 12) * coeff .low s 4 := mul_pos (by linarith [hs'.1]) hc4
  have h48 : 48 < (3 + u + v) * (s + 12) := by nlinarith [hu.1, hv.1, hs'.1]
  have hk5 : 0 < -48 * coeff .low s 4 + (3 + u + v) * ((s + 12) * coeff .low s 4) := by
    nlinarith [mul_pos hc4 (sub_pos.2 h48)]
  obtain ⟨hroots, hdu, hd1, hdv, hd2⟩ :=
    sextic_roots hf hf' hu hv hr1.eq_zero hr2.eq_zero hru.eq_zero hrv.eq_zero hk6 hk5 hk0
  refine ⟨u, hu, v, hv, fun z hz => ?_, fun z hz => ?_⟩
  · rw [IsRoot.def]
    exact hroots z hz.1
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption

end FivePointEnergy.Tasks.G1.Task_G1_3.CaseOne
