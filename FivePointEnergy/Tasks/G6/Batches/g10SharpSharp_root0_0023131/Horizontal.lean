module

public import FivePointEnergy.Tasks.G6.Batches.g10SharpSharp_root0_0023131.TwoVariables
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Opposite-pair compression for the branch where both lateral x-coordinates are nonpositive.
Strong convexity at the adjacent and north-pole pairs pays for the horizontal correction. -/

public section

namespace FivePointEnergy.Tasks.G6.Batches.g10SharpSharp_root0_0023131

/-- The horizontal corrections after taking the vertical opposite-pair averages. Here `A` and `C`
are sums of positive coordinates, `u` and `w` are their differences, `v` and `r` are the transverse
sums, and `s` is the difference of the two nonpositive x-coordinates. -/
theorem horizontal_budget {A C u w v r s p q d e α I J : ℝ}
    (hA : 19 / 10 ≤ A) (hC : 9 / 5 ≤ C)
    (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1 / 8) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1 / 8)
    (hs₀ : -r ≤ s)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 5 / 12) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 3 / 4)
    (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1 / 4) (he₀ : -(3 / 8) ≤ e)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 28000)
    (hu : u * A = p * d + v ^ 2) (hw : w * C = q * e + r * s)
    (hI : I = A * r + v * w + d * q) (hJ : J = u * s + v * C - p * e) :
    α * (u * r - v * w) ≤ 4000 * d ^ 2 + 1800 * e ^ 2 + 10000 * (I ^ 2 + J ^ 2) := by
  have ha : 0 < A := by linarith only [hA]
  have hc : 0 < C := by linarith only [hC]
  have hu₀ : 0 ≤ u := by
    apply nonneg_of_mul_nonneg_left _ ha
    rw [hu]
    positivity
  have hu₁ : u ≤ d / 4 + v / 14 := by
    apply le_of_mul_le_mul_right _ ha
    nlinarith only [hu, mul_nonneg hd₀ (show 0 ≤ A / 4 - p by linarith only [hA, hp₁]),
      mul_nonneg hv₀ (show 0 ≤ A / 14 - v by linarith only [hA, hv₁])]
  have hu₂ : u ≤ 1 / 10 := by linarith only [hu₁, hd₁, hv₁]
  have hI_aux (z : ℝ) (hw₁ : z - r / 14 ≤ w) : (9 / 5) * r + v * z ≤ I := by
    have hneg : 0 ≤ A - v / 14 - 9 / 5 := by linarith only [hA, hv₁]
    nlinarith only [hI, mul_nonneg hr₀ hneg, mul_nonneg hd₀ hq₀,
      mul_nonneg hv₀ (sub_nonneg.mpr hw₁)]
  have hJ_aux : (9 / 5) * v - r / 10 - p * e ≤ J := by
    have hs : -r - s ≤ 0 := by linarith only [hs₀]
    nlinarith only [hJ, mul_nonneg hv₀ (show 0 ≤ C - 9 / 5 by linarith only [hC]),
      mul_nonneg hu₀ (neg_nonneg.mpr hs), mul_nonneg hr₀ (show 0 ≤ 1 / 10 - u by linarith only [hu₂])]
  have hw_aux : -(r / 14 * C) ≤ r * s := by
    nlinarith only [mul_nonneg hr₀ (show 0 ≤ C / 14 - r by linarith only [hC, hr₁]),
      mul_nonneg hr₀ (show 0 ≤ s + r by linarith only [hs₀])]
  have hbase (z : ℝ) (hw₁ : z - r / 14 ≤ w) : u * r - v * w ≤ d * r / 4 + v * r / 7 - v * z := by
    nlinarith only [mul_le_mul_of_nonneg_right hu₁ hr₀, mul_le_mul_of_nonneg_left hw₁ hv₀]
  by_cases he : 0 ≤ e
  · have hs : 0 - r / 14 ≤ w := by
      apply le_of_mul_le_mul_right _ hc
      rw [hw]
      linarith only [hw_aux, mul_nonneg hq₀ he]
    have hi : (9 / 5) * r ≤ I := by linarith only [hI_aux 0 hs]
    have hj : (9 / 5) * v - r / 10 - (5 / 12) * e ≤ J := by
      have h := mul_le_mul_of_nonneg_right hp₁ he
      linarith only [hJ_aux, h]
    have hdot : 7 / 4 * (r ^ 2 + v ^ 2) ≤ I * r + J * v + (5 / 12) * e * v := by
      nlinarith only [mul_le_mul_of_nonneg_right hi hr₀, mul_le_mul_of_nonneg_right hj hv₀,
        sq_nonneg (r - v)]
    have hang : 15000 * (r ^ 2 + v ^ 2) ≤ 10000 * (I ^ 2 + J ^ 2) + 1800 * e ^ 2 := by
      nlinarith only [hdot, sq_nonneg (I - r), sq_nonneg (J - v), sq_nonneg (e - (7 / 3) * v),
        mul_nonneg he hv₀, sq_nonneg r, sq_nonneg v]
    have hl : α * (u * r - v * w) ≤ 7000 * d * r + 4000 * v * r := calc
      _ ≤ α * (d * r / 4 + v * r / 7) := by
        apply mul_le_mul_of_nonneg_left _ hα₀
        simpa using hbase 0 hs
      _ ≤ 28000 * (d * r / 4 + v * r / 7) := by
        exact mul_le_mul_of_nonneg_right hα₁ (by positivity)
      _ = _ := by ring
    nlinarith only [hl, hang, sq_nonneg (d - r), sq_nonneg (v - r),
      mul_nonneg hd₀ hr₀, sq_nonneg r, sq_nonneg v]
  · have he' : e ≤ 0 := le_of_not_ge he
    have hs : (5 / 12) * e - r / 14 ≤ w := by
      apply le_of_mul_le_mul_right _ hc
      rw [hw]
      have h : q ≤ (5 / 12) * C := by linarith only [hC, hq₁]
      have hg := mul_le_mul_of_nonpos_right h he'
      nlinarith only [hw_aux, hg]
    have hi : (9 / 5) * r - v / 5 ≤ I := by
      nlinarith only [hI_aux ((5 / 12) * e) hs,
        mul_le_mul_of_nonneg_left he₀ hv₀, hv₀]
    have hj : (9 / 5) * v - r / 10 ≤ J := by
      have h := mul_nonpos_of_nonneg_of_nonpos hp₀ he'
      linarith only [hJ_aux, h]
    have hdot : 33 / 20 * (r ^ 2 + v ^ 2) ≤ I * r + J * v := by
      nlinarith only [mul_le_mul_of_nonneg_right hi hr₀, mul_le_mul_of_nonneg_right hj hv₀,
        sq_nonneg (r - v)]
    have hang : 25000 * (r ^ 2 + v ^ 2) ≤ 10000 * (I ^ 2 + J ^ 2) := by
      nlinarith only [hdot, sq_nonneg (I - 8 / 5 * r), sq_nonneg (J - 8 / 5 * v),
        sq_nonneg r, sq_nonneg v]
    have hl : α * (u * r - v * w) ≤ 7000 * d * r + 4000 * v * r - (35000 / 3) * v * e := calc
      _ ≤ α * (d * r / 4 + v * r / 7 - v * ((5 / 12) * e)) :=
        mul_le_mul_of_nonneg_left (hbase ((5 / 12) * e) hs) hα₀
      _ ≤ 28000 * (d * r / 4 + v * r / 7 - v * ((5 / 12) * e)) := by
        apply mul_le_mul_of_nonneg_right hα₁
        have hslope : (0 : ℝ) ≤ 5 / 12 := by norm_num
        have h := mul_nonpos_of_nonneg_of_nonpos hv₀ (mul_nonpos_of_nonneg_of_nonpos hslope he')
        have h₀ : 0 ≤ d * r / 4 + v * r / 7 := by positivity
        linarith only [h, h₀]
      _ = _ := by ring
    nlinarith only [hl, hang, sq_nonneg (d - r), sq_nonneg (v - r), sq_nonneg (e + (10 / 3) * v),
      mul_nonneg hd₀ hr₀, mul_nonpos_of_nonneg_of_nonpos hv₀ he', sq_nonneg r, sq_nonneg v]

end FivePointEnergy.Tasks.G6.Batches.g10SharpSharp_root0_0023131
