module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational certificates for real powers and logarithms

The executable checks use exact rationals. Their correctness theorems apply to real
arguments, including rectangles that cross base one or exponent zero.
-/

@[expose] public section

open scoped BigOperators

namespace FivePointEnergy

/-- A positive rational base, signed numerator, and positive denominator determine a
real power. Raising both endpoints to the denominator gives a rational comparison. -/
def rpowPointCheck (x : ℚ) (n : ℤ) (d : ℕ) (lo hi : ℚ) : Bool :=
  decide (0 < x ∧ 0 < d ∧ 0 ≤ lo ∧ 0 ≤ hi ∧ lo ^ d ≤ x ^ n ∧ x ^ n ≤ hi ^ d)

theorem rpowPointCheck_sound {x : ℚ} {n : ℤ} {d : ℕ} {lo hi : ℚ}
    (h : rpowPointCheck x n d lo hi = true) :
    (x : ℝ) ^ ((n : ℝ) / d) ∈ Set.Icc (lo : ℝ) (hi : ℝ) := by
  obtain ⟨hx, hd, hlo, hhi, lower, upper⟩ := of_decide_eq_true h
  have hx' : (0 : ℝ) ≤ x := Rat.cast_nonneg.mpr hx.le
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hp : ((x : ℝ) ^ ((n : ℝ) / d)) ^ d = (x : ℝ) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx', div_mul_cancel₀ _ hd', Real.rpow_intCast]
  have hlo' : (0 : ℝ) ≤ lo := Rat.cast_nonneg.mpr hlo
  have hhi' : (0 : ℝ) ≤ hi := Rat.cast_nonneg.mpr hhi
  have hxp := Real.rpow_nonneg hx' ((n : ℝ) / d)
  refine ⟨(pow_le_pow_iff_left₀ hlo' hxp (Nat.ne_of_gt hd)).mp ?_,
    (pow_le_pow_iff_left₀ hxp hhi' (Nat.ne_of_gt hd)).mp ?_⟩
  · rw [hp]
    exact_mod_cast lower
  · rw [hp]
    exact_mod_cast upper

private theorem rpow_of_exponent_bounds {x s s₀ s₁ lo hi : ℝ}
    (hx : 0 < x) (hs : s ∈ Set.Icc s₀ s₁)
    (h₀ : x ^ s₀ ∈ Set.Icc lo hi) (h₁ : x ^ s₁ ∈ Set.Icc lo hi) :
    x ^ s ∈ Set.Icc lo hi := by
  by_cases h : 1 ≤ x
  · exact ⟨h₀.1.trans (Real.rpow_le_rpow_of_exponent_le h hs.1),
      (Real.rpow_le_rpow_of_exponent_le h hs.2).trans h₁.2⟩
  · have h' := (le_of_not_ge h)
    exact ⟨h₁.1.trans (Real.rpow_le_rpow_of_exponent_ge hx h' hs.2),
      (Real.rpow_le_rpow_of_exponent_ge hx h' hs.1).trans h₀.2⟩

/-- Uniform bounds on a positive-base rectangle from four corner bounds. -/
theorem rpow_mem_Icc_of_corner_bounds {a b s₀ s₁ x s lo hi : ℝ}
    (ha : 0 < a) (hx : x ∈ Set.Icc a b) (hs : s ∈ Set.Icc s₀ s₁)
    (ha₀ : a ^ s₀ ∈ Set.Icc lo hi) (ha₁ : a ^ s₁ ∈ Set.Icc lo hi)
    (hb₀ : b ^ s₀ ∈ Set.Icc lo hi) (hb₁ : b ^ s₁ ∈ Set.Icc lo hi) :
    x ^ s ∈ Set.Icc lo hi := by
  have hxpos := ha.trans_le hx.1
  have hau := rpow_of_exponent_bounds ha hs ha₀ ha₁
  have hbu := rpow_of_exponent_bounds (hxpos.trans_le hx.2) hs hb₀ hb₁
  by_cases hz : 0 ≤ s
  · exact ⟨hau.1.trans (Real.rpow_le_rpow ha.le hx.1 hz),
      (Real.rpow_le_rpow hxpos.le hx.2 hz).trans hbu.2⟩
  · have hz' := le_of_not_ge hz
    exact ⟨hbu.1.trans (Real.rpow_le_rpow_of_nonpos hxpos hx.2 hz'),
      (Real.rpow_le_rpow_of_nonpos ha hx.1 hz').trans hau.2⟩

/-- Certifies one enclosure for all bases and exponents between the given endpoints. -/
def rpowRectangleCheck (a b : ℚ) (n₀ : ℤ) (d₀ : ℕ) (n₁ : ℤ) (d₁ : ℕ)
    (lo hi : ℚ) : Bool :=
  rpowPointCheck a n₀ d₀ lo hi && rpowPointCheck a n₁ d₁ lo hi &&
  rpowPointCheck b n₀ d₀ lo hi && rpowPointCheck b n₁ d₁ lo hi

theorem rpowRectangleCheck_sound {a b : ℚ} {n₀ n₁ : ℤ} {d₀ d₁ : ℕ} {lo hi : ℚ}
    {x s : ℝ} (h : rpowRectangleCheck a b n₀ d₀ n₁ d₁ lo hi = true)
    (hx : x ∈ Set.Icc (a : ℝ) (b : ℝ))
    (hs : s ∈ Set.Icc ((n₀ : ℝ) / d₀) ((n₁ : ℝ) / d₁)) :
    x ^ s ∈ Set.Icc (lo : ℝ) (hi : ℝ) := by
  simp only [rpowRectangleCheck, Bool.and_eq_true] at h
  have ha : (0 : ℚ) < a := (of_decide_eq_true h.1.1.1).1
  exact rpow_mem_Icc_of_corner_bounds (Rat.cast_pos.mpr ha) hx hs
    (rpowPointCheck_sound h.1.1.1) (rpowPointCheck_sound h.1.1.2)
    (rpowPointCheck_sound h.1.2) (rpowPointCheck_sound h.2)

/-- Rational substitution for the logarithm series. -/
def logTransform (x : ℚ) : ℚ := (x - 1) / (x + 1)

/-- Twice the first n terms of the odd-power series at the rational substitution. -/
def logPartialSum (x : ℚ) (n : ℕ) : ℚ :=
  2 * ∑ i ∈ Finset.range n, logTransform x ^ (2 * i + 1) / (2 * (i : ℚ) + 1)

/-- Absolute error bound for the truncated logarithm series. -/
def logRemainderBound (x : ℚ) (n : ℕ) : ℚ :=
  let z := logTransform x
  2 * (|z| ^ (2 * n + 1) / (1 - z ^ 2))

theorem log_series_enclosure {x : ℚ} (hx : 0 < x) (n : ℕ) :
    Real.log (x : ℝ) ∈
      Set.Icc ((logPartialSum x n : ℝ) - (logRemainderBound x n : ℝ))
        ((logPartialSum x n : ℝ) + (logRemainderBound x n : ℝ)) := by
  let z : ℝ := (x - 1 : ℝ) / (x + 1 : ℝ)
  have hx' : (0 : ℝ) < x := Rat.cast_pos.mpr hx
  have hden : 0 < (x + 1 : ℝ) := by positivity
  have hz : |z| < 1 := by
    refine abs_lt.mpr ⟨?_, ?_⟩
    · change -1 < ((x : ℝ) - 1) / ((x : ℝ) + 1)
      apply (lt_div_iff₀ hden).2
      linarith
    · change ((x : ℝ) - 1) / ((x : ℝ) + 1) < 1
      apply (div_lt_iff₀ hden).2
      linarith
  have hzEq : (1 + z) / (1 - z) = (x : ℝ) := by
    apply (div_eq_iff (ne_of_gt (sub_pos.mpr ((abs_lt.mp hz).2)))).2
    dsimp [z]
    field_simp [hden.ne']
    ring
  have hrem := Real.sum_range_sub_log_div_le hz n
  rw [hzEq] at hrem
  have hsum :
      (logPartialSum x n : ℝ) = 2 * ∑ i ∈ Finset.range n, z ^ (2 * i + 1) / (2 * (i : ℝ) + 1) := by
    simp [logPartialSum, logTransform, z]
  have hrad : (logRemainderBound x n : ℝ) = 2 * (|z| ^ (2 * n + 1) / (1 - z ^ 2)) := by
    simp [logRemainderBound, logTransform, z, Rat.cast_abs]
  rw [hsum, hrad]
  have ⟨hl, hu⟩ := abs_le.mp hrem
  exact ⟨by linarith only [hl], by linarith only [hu]⟩

/-- Check that the series with its error bound fits in the given rational enclosure. -/
def logCheck (x : ℚ) (n : ℕ) (lo hi : ℚ) : Bool :=
  decide (0 < x ∧ lo ≤ logPartialSum x n - logRemainderBound x n ∧
    logPartialSum x n + logRemainderBound x n ≤ hi)

theorem logCheck_sound {x : ℚ} {n : ℕ} {lo hi : ℚ} (h : logCheck x n lo hi = true) :
    Real.log (x : ℝ) ∈ Set.Icc (lo : ℝ) (hi : ℝ) := by
  obtain ⟨hx, hl, hu⟩ := of_decide_eq_true h
  have he := log_series_enclosure hx n
  exact ⟨(by exact_mod_cast hl : (lo : ℝ) ≤ _).trans he.1,
    he.2.trans (by exact_mod_cast hu : _ ≤ (hi : ℝ))⟩

/-- Check the lower and upper endpoints of a positive interval for a common logarithm enclosure. -/
def logRectangleCheck (a b : ℚ) (n : ℕ) (lo hi : ℚ) : Bool :=
  logCheck a n lo hi && logCheck b n lo hi

theorem logRectangleCheck_sound {a b : ℚ} {n : ℕ} {lo hi : ℚ} {x : ℝ}
    (h : logRectangleCheck a b n lo hi = true) (hx : x ∈ Set.Icc (a : ℝ) (b : ℝ)) :
    Real.log x ∈ Set.Icc (lo : ℝ) (hi : ℝ) := by
  simp only [logRectangleCheck, Bool.and_eq_true] at h
  have ha : (0 : ℚ) < a := (of_decide_eq_true h.1).1
  have ha' : (0 : ℝ) < a := Rat.cast_pos.mpr ha
  have hx' := ha'.trans_le hx.1
  exact ⟨(logCheck_sound h.1).1.trans (Real.log_le_log ha' hx.1),
    (Real.log_le_log hx' hx.2).trans (logCheck_sound h.2).2⟩

end FivePointEnergy

