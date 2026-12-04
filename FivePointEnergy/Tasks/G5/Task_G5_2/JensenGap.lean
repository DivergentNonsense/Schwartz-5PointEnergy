module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
# Finite-weight Jensen gap
This is the analytic estimate in Schwartz, Lemma 9.6 (A1), equation (141).
Subtract the tangent at the weighted mean. Its linear contribution sums to zero,
and the power remainder is bounded by a quadratic using an elementary recurrence.
The weighted quadratic deviation is at most the squared radius of the data interval.
-/

@[expose] public section

namespace FivePointEnergy.Tasks.G5.Task_G5_2.JensenGap

/-- Remainder after subtracting a tangent to the power of degree `n + 2`. -/
private def tangentRemainder (n : ℕ) (x u : ℝ) : ℝ :=
  x ^ (n + 2) - u ^ (n + 2) - (n + 2 : ℝ) * u ^ (n + 1) * (x - u)

private theorem tangentRemainder_zero (x u : ℝ) :
    tangentRemainder 0 x u = (x - u) ^ 2 := by
  unfold tangentRemainder
  norm_num; ring

private theorem tangentRemainder_succ (n : ℕ) (x u : ℝ) :
    tangentRemainder (n + 1) x u =
      x * tangentRemainder n x u + (n + 2 : ℝ) * u ^ (n + 1) * (x - u) ^ 2 := by
  unfold tangentRemainder
  have hx : x ^ (n + 1 + 2) = x ^ (n + 2) * x := by
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ]
  have hu : u ^ (n + 1 + 2) = u ^ (n + 2) * u := by
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ]
  have hu' : u ^ (n + 1 + 1) = u ^ (n + 1) * u := pow_succ _ _
  simp only [hx, hu, hu']
  push_cast
  ring

private theorem tangentRemainder_bounds (n : ℕ) {x u M : ℝ}
    (hx : 0 ≤ x) (hu : 0 ≤ u) (hxM : x ≤ M) (huM : u ≤ M) :
    0 ≤ tangentRemainder n x u ∧
      tangentRemainder n x u ≤
        ((n + 2 : ℝ) * (n + 1) / 2) * M ^ n * (x - u) ^ 2 := by
  have hM : 0 ≤ M := hx.trans hxM
  induction n with
  | zero =>
    rw [tangentRemainder_zero]
    constructor
    · exact sq_nonneg _
    · norm_num
  | succ n ih =>
    rw [tangentRemainder_succ]
    constructor
    · have := ih.1
      positivity
    · calc
        _ ≤
            M * (((n + 2 : ℝ) * (n + 1) / 2) * M ^ n * (x - u) ^ 2) +
              (n + 2 : ℝ) * M ^ (n + 1) * (x - u) ^ 2 :=
          add_le_add (mul_le_mul hxM ih.2 ih.1 hM)
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu huM _) (by positivity))
              (sq_nonneg _))
        _ = _ := by
          simp only [pow_succ M n]
          push_cast
          ring

open scoped BigOperators

/-- Lemma 9.6 for nonnegative data in an enclosing interval `[m, M]`.
Take `m` and `M` to be the minimum and maximum of the data to recover the paper's
bound. The exponent is written `n + 2` so its lower bound is built into the type. -/
theorem jensenGap_bounds {ι : Type*} [Fintype ι]
    (w x : ι → ℝ) (m M : ℝ) (n : ℕ) (hm : 0 ≤ m) (hmM : m ≤ M)
    (hw : ∀ i, 0 ≤ w i) (hwSum : ∑ i, w i = 1)
    (hx : ∀ i, x i ∈ Set.Icc m M) :
    let u := ∑ i, w i * x i
    0 ≤ (∑ i, w i * x i ^ (n + 2)) - u ^ (n + 2) ∧
      (∑ i, w i * x i ^ (n + 2)) - u ^ (n + 2) ≤
        ((n + 2 : ℝ) * (n + 1) / 8) * M ^ n * (M - m) ^ 2 := by
  classical
  let u : ℝ := ∑ i, w i * x i
  change 0 ≤ (∑ i, w i * x i ^ (n + 2)) - u ^ (n + 2) ∧
    (∑ i, w i * x i ^ (n + 2)) - u ^ (n + 2) ≤
      ((n + 2 : ℝ) * (n + 1) / 8) * M ^ n * (M - m) ^ 2
  have hM : 0 ≤ M := hm.trans hmM
  have hwConst (c : ℝ) : ∑ i, w i * c = c := by
    rw [← Finset.sum_mul, hwSum, one_mul]
  have huLo : m ≤ u := by
    calc
      m = ∑ i, w i * m := (hwConst m).symm
      _ ≤ u := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i).1 (hw i)
  have huHi : u ≤ M := by
    calc
      u ≤ ∑ i, w i * M :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i).2 (hw i)
      _ = M := hwConst M
  have hu : 0 ≤ u := hm.trans huLo
  have hcenter : ∑ i, w i * (x i - u) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, hwConst]
    change u - u = 0
    exact sub_self _
  let mid : ℝ := (m + M) / 2
  let radius : ℝ := (M - m) / 2
  have hpoint (i : ι) : (x i - mid) ^ 2 ≤ radius ^ 2 := by
    have hmul := mul_nonneg (sub_nonneg.mpr (hx i).1) (sub_nonneg.mpr (hx i).2)
    dsimp [mid, radius]
    nlinarith only [hmul]
  have hmidSum : ∑ i, w i * (x i - mid) ^ 2 ≤ radius ^ 2 := by
    calc
      _ ≤ ∑ i, w i * radius ^ 2 := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hpoint i) (hw i)
      _ = _ := hwConst _
  have hdecomp : ∑ i, w i * (x i - mid) ^ 2 =
      (∑ i, w i * (x i - u) ^ 2) + (u - mid) ^ 2 := by
    have hexpand (i : ι) : w i * (x i - mid) ^ 2 =
        w i * (x i - u) ^ 2 + (2 * (u - mid)) * (w i * (x i - u)) +
          w i * (u - mid) ^ 2 := by ring
    simp only [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum,
      hcenter, mul_zero, add_zero, hwConst]
  have hvariance : (∑ i, w i * (x i - u) ^ 2) ≤ radius ^ 2 := by
    rw [hdecomp] at hmidSum
    exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) hmidSum
  let C : ℝ := ((n + 2 : ℝ) * (n + 1) / 2) * M ^ n
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hR (i : ι) : 0 ≤ tangentRemainder n (x i) u ∧
      tangentRemainder n (x i) u ≤ C * (x i - u) ^ 2 :=
    tangentRemainder_bounds n (hm.trans (hx i).1) hu (hx i).2 huHi
  have hgap : ∑ i, w i * tangentRemainder n (x i) u =
      (∑ i, w i * x i ^ (n + 2)) - u ^ (n + 2) := by
    have hexpand (i : ι) : w i * tangentRemainder n (x i) u =
        w i * x i ^ (n + 2) - w i * u ^ (n + 2) -
          ((n + 2 : ℝ) * u ^ (n + 1)) * (w i * (x i - u)) := by
      unfold tangentRemainder
      ring
    simp only [hexpand, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hcenter, mul_zero, sub_zero, hwConst]
  rw [← hgap]
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hR i).1
  · calc
      _ ≤ ∑ i, C * (w i * (x i - u) ^ 2) := by
        apply Finset.sum_le_sum
        intro i _
        calc
          w i * tangentRemainder n (x i) u ≤ w i * (C * (x i - u) ^ 2) :=
            mul_le_mul_of_nonneg_left (hR i).2 (hw i)
          _ = _ := by ring
      _ = C * (∑ i, w i * (x i - u) ^ 2) := by rw [Finset.mul_sum]
      _ ≤ C * radius ^ 2 := mul_le_mul_of_nonneg_left hvariance hC
      _ = _ := by dsimp [C, radius]; ring

end FivePointEnergy.Tasks.G5.Task_G5_2.JensenGap
