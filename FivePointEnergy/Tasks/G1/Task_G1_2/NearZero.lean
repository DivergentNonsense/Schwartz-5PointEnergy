module

public import FivePointEnergy.Tasks.G1.Task_G1_3.CaseOne
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # G1-2: the first three Case 1 coefficients near `s = 0`

With `x = s/2`, `a = log 2` and `b = log (3/2)`, the coefficient `792 cᵢ` equals
`e^{-a x} · lin2 …(x)` (as in `CaseOne.coeff_four_eq`). Each `lin2` vanishes at `0`, has
slope at least `d` there, and has second derivative at least `-M` on `[0, 1/4]`. Hence it is at
least `d x - (M/2) x² > 0` on `(0, 1/4]`. The pairs `(d, M)` are `(196, 935)`, `(29, 90)` and
`(11/5, 15)`.
-/

@[expose] public section

noncomputable section

open Real

namespace FivePointEnergy.Tasks.G1.Task_G1_2.NearZero

open FivePointEnergy.TaskStatements.G1 FivePointEnergy.Tasks.G1.Task_G1_3.CaseOne

/-- `f(0) = 0`, `f'(0) ≥ d` and `f'' ≥ -M` on `[0, T]` give `f x ≥ d x - (M/2) x²`. -/
theorem lower_of_second {f f' f'' : ℝ → ℝ} {T d M : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (h0 : f 0 = 0) (h1 : d ≤ f' 0) (h2 : ∀ x ∈ Set.Icc 0 T, -M ≤ f'' x) :
    ∀ x ∈ Set.Icc 0 T, d * x - M / 2 * x ^ 2 ≤ f x := by
  have hg : ∀ x, HasDerivAt (fun y => f y - (d * y - M / 2 * (y * y))) (f' x - d + M * x) x := by
    intro x
    exact ((hf x).sub (((hasDerivAt_id' x).const_mul d).sub
      (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).const_mul (M / 2)))).congr_deriv (by ring)
  have hg' : ∀ x, HasDerivAt (fun y => f' y - d + M * y) (f'' x + M) x := by
    intro x
    exact (((hf' x).sub_const d).add ((hasDerivAt_id' x).const_mul M)).congr_deriv (by ring)
  have hmono' : MonotoneOn (fun y => f' y - d + M * y) (Set.Icc 0 T) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      (fun x _ => (hg' x).continuousAt.continuousWithinAt)
      (fun x _ => (hg' x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        rw [(hg' x).deriv]
        linarith [h2 x (Set.Ioo_subset_Icc_self hx)])
  have hpos' : ∀ x ∈ Set.Icc 0 T, 0 ≤ f' x - d + M * x := by
    intro x hx
    have h := hmono' ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1
    simp only at h
    linarith
  have hmono : MonotoneOn (fun y => f y - (d * y - M / 2 * (y * y))) (Set.Icc 0 T) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      (fun x _ => (hg x).continuousAt.continuousWithinAt)
      (fun x _ => (hg x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        rw [(hg x).deriv]
        exact hpos' x (Set.Ioo_subset_Icc_self hx))
  intro x hx
  have h := hmono ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1
  simp only [h0] at h
  nlinarith [h]

/-- Numerical consequences of `CaseOne.Bounds`. -/
theorem bounds_num {a b : ℝ} (h : Bounds a b) :
    0.6931471803 < a ∧ a < 0.6931471808 ∧ 0.4054571803 < b ∧ b < 0.4054771808 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, by linarith, by linarith⟩

theorem lin2_A1_pos {a b : ℝ} (h : Bounds a b) :
    ∀ x ∈ Set.Ioc (0 : ℝ) (1 / 4), 0 < lin2 792 (-108) 1152 (-576) (-1944) 0 a b x := by
  obtain ⟨ha1, ha2, hb1, hb2⟩ := bounds_num h
  have hlow := lower_of_second (T := 1 / 4) (d := 196) (M := 935)
    (hasDerivAt_lin2 792 (-108) 1152 (-576) (-1944) 0 a b) (hasDerivAt_lin2 _ _ _ _ _ _ a b)
    (by simp only [lin2]; norm_num)
    (by simp only [lin2]; norm_num; linarith)
    (by
      intro x hx
      obtain ⟨hx0, hx1⟩ := hx
      have hEb := exp_pos (-(b * x))
      have hEa : exp (-(a * x)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
      have hc : 0 ≤ 1152 * b ^ 2 + 1152 * b - 576 * b ^ 2 * x := by nlinarith
      have ha : a ^ 2 < 0.4805 := by nlinarith
      simp only [lin2]
      nlinarith [mul_nonneg hc hEb.le, mul_le_mul_of_nonneg_left hEa (by positivity : 0 ≤ a ^ 2)])
  intro x hx
  have h' := hlow x ⟨hx.1.le, hx.2⟩
  nlinarith [hx.1, hx.2]

theorem lin2_A2_pos {a b : ℝ} (h : Bounds a b) :
    ∀ x ∈ Set.Ioc (0 : ℝ) (1 / 4), 0 < lin2 (-1254) 174 (-96) 752 1350 0 a b x := by
  obtain ⟨ha1, ha2, hb1, hb2⟩ := bounds_num h
  have hlow := lower_of_second (T := 1 / 4) (d := 29) (M := 90)
    (hasDerivAt_lin2 (-1254) 174 (-96) 752 1350 0 a b) (hasDerivAt_lin2 _ _ _ _ _ _ a b)
    (by simp only [lin2]; norm_num)
    (by simp only [lin2]; norm_num; linarith)
    (by
      intro x hx
      obtain ⟨hx0, hx1⟩ := hx
      have hEb := exp_pos (-(b * x))
      have hEb1 : exp (-(b * x)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
      have hEa : 1 - a / 4 ≤ exp (-(a * x)) := by
        have := add_one_le_exp (-(a * x))
        nlinarith
      have hc : -96 * b ^ 2 - 1504 * b + 752 * b ^ 2 * x ≤ 0 := by nlinarith
      have hc' : -626 ≤ -96 * b ^ 2 - 1504 * b := by nlinarith
      have hq : 536 ≤ 1350 * a ^ 2 * (1 - a / 4) := by nlinarith
      simp only [lin2]
      nlinarith [mul_le_mul_of_nonpos_left hEb1 hc,
        mul_le_mul_of_nonneg_left hEa (by positivity : 0 ≤ 1350 * a ^ 2),
        mul_nonneg (by positivity : 0 ≤ 752 * b ^ 2 * x) hEb.le])
  intro x hx
  have h' := hlow x ⟨hx.1.le, hx.2⟩
  nlinarith [hx.1, hx.2]

theorem lin2_A3_pos {a b : ℝ} (h : Bounds a b) :
    ∀ x ∈ Set.Ioc (0 : ℝ) (1 / 4), 0 < lin2 528 (-78) (-312) (-196) (-216) 0 a b x := by
  obtain ⟨ha1, ha2, hb1, hb2⟩ := bounds_num h
  have hlow := lower_of_second (T := 1 / 4) (d := 11 / 5) (M := 15)
    (hasDerivAt_lin2 528 (-78) (-312) (-196) (-216) 0 a b) (hasDerivAt_lin2 _ _ _ _ _ _ a b)
    (by simp only [lin2]; norm_num)
    (by simp only [lin2]; norm_num; linarith)
    (by
      intro x hx
      obtain ⟨hx0, hx1⟩ := hx
      have hEa : exp (-(a * x)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
      have hEb : 1 - b / 4 ≤ exp (-(b * x)) := by
        have := add_one_le_exp (-(b * x))
        nlinarith
      have hc : 99 ≤ -312 * b ^ 2 + 392 * b - 196 * b ^ 2 * x := by nlinarith
      have hq : 88.9 ≤ 99 * (1 - b / 4) := by nlinarith
      have ha : a ^ 2 < 0.4805 := by nlinarith
      simp only [lin2]
      nlinarith [mul_le_mul hc hEb (by nlinarith) (by nlinarith),
        mul_le_mul_of_nonneg_left hEa (by positivity : 0 ≤ a ^ 2)])
  intro x hx
  have h' := hlow x ⟨hx.1.le, hx.2⟩
  nlinarith [hx.1, hx.2]

end FivePointEnergy.Tasks.G1.Task_G1_2.NearZero
