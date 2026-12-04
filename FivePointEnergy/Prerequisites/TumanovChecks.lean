module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

open scoped InnerProductSpace

public section

namespace FivePointEnergy

/-- Conversion from the squared chord potential to Tumanov's inner-product potential. -/
theorem biquadratic_chord_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x y : V) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (4 - ‖x - y‖ ^ 2) ^ 2 = 4 * (1 + ⟪x, y⟫_ℝ) ^ 2 := by
  rw [norm_sub_sq_real, hx, hy]
  ring

private theorem cubic_strictMono : StrictMono (fun r : ℝ => 6 * r ^ 3 + 3 * r + 1) := by
  intro a b hab
  have hsq : 0 ≤ a ^ 2 + a * b + b ^ 2 := by
    nlinarith [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b]
  have hp : 0 ≤ (b - a) * (a ^ 2 + a * b + b ^ 2) :=
    mul_nonneg (sub_nonneg.mpr hab.le) hsq
  nlinarith

/-- The square-pyramid candidate in Tumanov §6 has greater energy than the TBP. -/
theorem tumanovPyramidEnergy_gt (r : ℝ) (hr : 6 * r ^ 3 + 3 * r + 1 = 0) :
    (27 : ℝ) / 4 < 4 * (r + 1) ^ 2 + 4 * (r ^ 2 + 1) ^ 2 + 2 * (2 * r ^ 2) ^ 2 := by
  have hlo : -(287 : ℝ) / 1000 < r := by
    by_contra! h
    have hc := cubic_strictMono.monotone h
    change 6 * r ^ 3 + 3 * r + 1 ≤
      6 * (-(287 : ℝ) / 1000) ^ 3 + 3 * (-(287 : ℝ) / 1000) + 1 at hc
    rw [hr] at hc
    norm_num at hc
  have hhi : r < -(285 : ℝ) / 1000 := by
    by_contra! h
    have hc := cubic_strictMono.monotone h
    change 6 * (-(285 : ℝ) / 1000) ^ 3 + 3 * (-(285 : ℝ) / 1000) + 1 ≤
      6 * r ^ 3 + 3 * r + 1 at hc
    rw [hr] at hc
    norm_num at hc
  have hquartic : 6 * r ^ 4 + 3 * r ^ 2 + r = 0 := by
    nlinarith [congrArg (fun x : ℝ => r * x) hr]
  have henergy :
      4 * (r + 1) ^ 2 + 4 * (r ^ 2 + 1) ^ 2 + 2 * (2 * r ^ 2) ^ 2 =
        6 * r ^ 2 + 6 * r + 8 := by
    nlinarith [hquartic]
  rw [henergy]
  have hsquare : (285 : ℝ) ^ 2 / 1000000 ≤ r ^ 2 := by
    nlinarith [sq_nonneg (r + 285 / 1000)]
  nlinarith

end FivePointEnergy
