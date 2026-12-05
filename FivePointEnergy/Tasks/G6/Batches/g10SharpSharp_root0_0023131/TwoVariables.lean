module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two-variable lower model for the nonpositive competition branch. -/

@[expose] public section

open scoped BigOperators

namespace FivePointEnergy.Tasks.G6.Batches.g10SharpSharp_root0_0023131

def pairPolynomial {R : Type*} [CommRing R] (u : R) : R := u ^ 10 + 28 * u ^ 5 + 102 * u ^ 2

def pairSlope {R : Type*} [CommRing R] (u : R) : R := 10 * u ^ 9 + 140 * u ^ 4 + 204 * u

private def powerRemainder (n : ℕ) (b u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (k + 1 : ℕ) * b ^ k * u ^ (n - 1 - k)

private def remainder (b u : ℝ) : ℝ := powerRemainder 9 b u + 28 * powerRemainder 4 b u + 102

private theorem remainder_mono {a b u v : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hab : a ≤ b) (huv : u ≤ v) : remainder a u ≤ remainder b v := by
  have h (n : ℕ) : powerRemainder n a u ≤ powerRemainder n b v := by
    unfold powerRemainder
    apply Finset.sum_le_sum
    intro k _
    have hc : (0 : ℝ) ≤ (↑(k + 1) : ℝ) := by positivity
    have hb : 0 ≤ b := ha.trans hab
    gcongr
  unfold remainder
  linarith [h 9, h 4]

private theorem slope_remainder (b u : ℝ) :
    pairPolynomial u = pairPolynomial b + pairSlope b * (u - b) + (u - b) ^ 2 * remainder b u := by
  simp [pairPolynomial, pairSlope, remainder, powerRemainder, Finset.sum_range_succ]
  ring

private theorem bound_tangent {a c b u : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hab : a ≤ b) (hcu : c ≤ u) {k : ℝ} (hk : k ≤ remainder a c) :
    pairPolynomial b + pairSlope b * (u - b) + k * (u - b) ^ 2 ≤ pairPolynomial u := by
  rw [slope_remainder b u]
  have h := mul_le_mul_of_nonneg_right (hk.trans (remainder_mono ha hc hab hcu)) (sq_nonneg (u - b))
  linarith

theorem tangent {b u : ℝ} (hb : 0 ≤ b) (hu : 0 ≤ u) :
    pairPolynomial b + pairSlope b * (u - b) ≤ pairPolynomial u := by
  simpa using bound_tangent (a := 0) (c := 0) le_rfl le_rfl hb hu (k := 0) (by
    norm_num [remainder, powerRemainder, Finset.sum_range_succ])

theorem adjacent_tangent {b u : ℝ} (hb : 2 ≤ b) (hu : 7 / 4 ≤ u) :
    pairPolynomial b + pairSlope b * (u - b) + 10000 * (u - b) ^ 2 ≤ pairPolynomial u := by
  exact bound_tangent (by norm_num) (by norm_num) hb hu (by
    norm_num [remainder, powerRemainder, Finset.sum_range_succ])

theorem north_x_tangent {b u : ℝ} (hb : 3 / 2 ≤ b) (hu : 3 / 2 ≤ u) :
    pairPolynomial b + pairSlope b * (u - b) + 2000 * (u - b) ^ 2 ≤ pairPolynomial u := by
  exact bound_tangent (by norm_num) (by norm_num) hb hu (by
    norm_num [remainder, powerRemainder, Finset.sum_range_succ])

theorem north_y_tangent {b u : ℝ} (hb : 5 / 4 ≤ b) (hu : 5 / 4 ≤ u) :
    pairPolynomial b + pairSlope b * (u - b) + 900 * (u - b) ^ 2 ≤ pairPolynomial u := by
  exact bound_tangent (by norm_num) (by norm_num) hb hu (by
    norm_num [remainder, powerRemainder, Finset.sum_range_succ])

def heightModel {R : Type*} [Field R] (p q : R) : R :=
  4 * pairPolynomial (2 + p * q / 2) + 2 * pairPolynomial (2 - p) + 2 * pairPolynomial (2 - q)

private def estimate {R : Type*} [Field R] (p₀ q₀ p q : R) : R :=
  heightModel p₀ q₀ + 2 * pairSlope (2 + p₀ * q₀ / 2) * (p * q - p₀ * q₀)
    - 2 * pairSlope (2 - p₀) * (p - p₀) - 2 * pairSlope (2 - q₀) * (q - q₀)

private theorem estimate_le {p₀ q₀ p q : ℝ}
    (hp₀ : 0 ≤ p₀) (hq₀ : 0 ≤ q₀) (hp₀' : p₀ ≤ 2) (hq₀' : q₀ ≤ 2)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hp' : p ≤ 2) (hq' : q ≤ 2) :
    estimate p₀ q₀ p q ≤ heightModel p q := by
  have ha := tangent (b := 2 + p₀ * q₀ / 2) (u := 2 + p * q / 2) (by positivity) (by positivity)
  have hb := tangent (b := 2 - p₀) (u := 2 - p) (sub_nonneg.mpr hp₀') (sub_nonneg.mpr hp')
  have hc := tangent (b := 2 - q₀) (u := 2 - q) (sub_nonneg.mpr hq₀') (sub_nonneg.mpr hq')
  unfold estimate heightModel
  linarith only [ha, hb, hc]

private theorem linear_bound {l u t c s k : ℝ} (hl : l ≤ t) (hu : t ≤ u)
    (ha : k < c + s * l) (hb : k < c + s * u) : k < c + s * t := by
  by_cases hs : 0 ≤ s
  · linarith only [ha, mul_le_mul_of_nonneg_left hl hs]
  · linarith only [hb, mul_le_mul_of_nonpos_left hu (le_of_not_ge hs)]

private theorem corners {a b c d p q x y : ℝ}
    (ha : a ≤ p) (hb : p ≤ b) (hc : c ≤ q) (hd : q ≤ d)
    (h₀ : 14363 < estimate x y a c) (h₁ : 14363 < estimate x y b c)
    (h₂ : 14363 < estimate x y a d) (h₃ : 14363 < estimate x y b d) :
    14363 < estimate x y p q := by
  have hp (s t : ℝ) : estimate x y s t = estimate x y 0 t +
      (estimate x y 1 t - estimate x y 0 t) * s := by
    unfold estimate
    ring
  have hq (s t : ℝ) : estimate x y s t = estimate x y s 0 +
      (estimate x y s 1 - estimate x y s 0) * t := by
    unfold estimate
    ring
  have h₄ : 14363 < estimate x y p c := by
    rw [hp a c] at h₀
    rw [hp b c] at h₁
    rw [hp p c]
    exact linear_bound ha hb h₀ h₁
  have h₅ : 14363 < estimate x y p d := by
    rw [hp a d] at h₂
    rw [hp b d] at h₃
    rw [hp p d]
    exact linear_bound ha hb h₂ h₃
  rw [hq p c] at h₄
  rw [hq p d] at h₅
  rw [hq p q]
  exact linear_bound hc hd h₄ h₅

private inductive Tree
  | leaf
  | split (leftBottom rightBottom leftTop rightTop : Tree)

private def check (a b c d : ℚ) : Tree → Bool
  | .leaf =>
    let x := (a + b) / 2
    let y := (c + d) / 2
    decide ((14363 : ℚ) < estimate x y a c) && decide ((14363 : ℚ) < estimate x y b c) &&
      decide ((14363 : ℚ) < estimate x y a d) && decide ((14363 : ℚ) < estimate x y b d)
  | .split bl br tl tr =>
    let x := (a + b) / 2
    let y := (c + d) / 2
    check a x c y bl && check x b c y br && check a x y d tl && check x b y d tr

private theorem cast_estimate (p₀ q₀ p q : ℚ) :
    (↑(estimate p₀ q₀ p q) : ℝ) = estimate (p₀ : ℝ) (q₀ : ℝ) (p : ℝ) (q : ℝ) := by
  simp only [estimate, heightModel, pairPolynomial, pairSlope, Rat.cast_add, Rat.cast_sub,
    Rat.cast_pow, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat]

private theorem check_sound (t : Tree) {a b c d : ℚ}
    (ha : 0 ≤ a) (hb : b ≤ 2) (hc : 0 ≤ c) (hd : d ≤ 2)
    (hcheck : check a b c d t = true) {p q : ℝ}
    (hap : (a : ℝ) ≤ p) (hpb : p ≤ (b : ℝ)) (hcq : (c : ℝ) ≤ q) (hqd : q ≤ (d : ℝ)) :
    14363 < heightModel p q := by
  induction t generalizing a b c d with
  | leaf =>
    have ha' : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hb' : (b : ℝ) ≤ 2 := by exact_mod_cast hb
    have hc' : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have hd' : (d : ℝ) ≤ 2 := by exact_mod_cast hd
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    rcases hcheck with ⟨⟨⟨h₀, h₁⟩, h₂⟩, h₃⟩
    let x := (a + b) / 2
    let y := (c + d) / 2
    have step {m n : ℚ} (h : 14363 < estimate x y m n) :
        (14363 : ℝ) < estimate (x : ℝ) (y : ℝ) (m : ℝ) (n : ℝ) := by
      rw [← cast_estimate]
      exact_mod_cast h
    have hx : (0 : ℝ) ≤ (x : ℝ) := by push_cast [x]; linarith
    have hy : (0 : ℝ) ≤ (y : ℝ) := by push_cast [y]; linarith
    have hx' : (x : ℝ) ≤ 2 := by push_cast [x]; linarith
    have hy' : (y : ℝ) ≤ 2 := by push_cast [y]; linarith
    exact (corners hap hpb hcq hqd (step h₀) (step h₁) (step h₂) (step h₃)).trans_le
      (estimate_le hx hy hx' hy' (ha'.trans hap) (hc'.trans hcq) (hpb.trans hb') (hqd.trans hd'))
  | split bl br tl tr ihbl ihbr ihtl ihtr =>
    have hab : a ≤ b := by exact_mod_cast hap.trans hpb
    have hcd : c ≤ d := by exact_mod_cast hcq.trans hqd
    simp only [check, Bool.and_eq_true] at hcheck
    rcases hcheck with ⟨⟨⟨hbl, hbr⟩, htl⟩, htr⟩
    let x := (a + b) / 2
    let y := (c + d) / 2
    have hx : 0 ≤ x := by dsimp [x]; linarith
    have hx' : x ≤ 2 := by dsimp [x]; linarith
    have hy : 0 ≤ y := by dsimp [y]; linarith
    have hy' : y ≤ 2 := by dsimp [y]; linarith
    by_cases hp : p ≤ (x : ℝ) <;> by_cases hq : q ≤ (y : ℝ)
    · exact ihbl ha hx' hc hy' hbl hap hp hcq hq
    · exact ihtl ha hx' hy hd htl hap hp (le_of_not_ge hq) hqd
    · exact ihbr hx hb hc hy' hbr (le_of_not_ge hp) hpb hcq hq
    · exact ihtr hx hb hy hd htr (le_of_not_ge hp) hpb (le_of_not_ge hq) hqd

private def certificate : Tree :=
  (.split
    (.split
      .leaf
      .leaf
      .leaf
      (.split .leaf .leaf .leaf .leaf))
    (.split
      (.split .leaf .leaf .leaf .leaf)
      (.split .leaf .leaf .leaf .leaf)
      (.split .leaf .leaf .leaf .leaf)
      (.split .leaf .leaf .leaf .leaf))
    (.split
      (.split .leaf .leaf .leaf .leaf)
      (.split .leaf .leaf .leaf .leaf)
      (.split
        .leaf
        .leaf
        (.split
          .leaf
          .leaf
          .leaf
          (.split .leaf .leaf .leaf .leaf))
        (.split
          .leaf
          .leaf
          (.split .leaf .leaf .leaf .leaf)
          .leaf))
      (.split .leaf .leaf .leaf .leaf))
    (.split
      (.split .leaf .leaf .leaf .leaf)
      .leaf
      .leaf
      .leaf))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem certificate_ok : check 0 (5 / 12) 0 (3 / 4) certificate = true := by
  decide +kernel

/-- The stronger threshold from the independent competition certificate in PR #177. -/
theorem heightModel_gt_14363 {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 5 / 12)
    (hq : 0 ≤ q) (hq' : q ≤ 3 / 4) : 14363 < heightModel p q := by
  apply check_sound certificate (by norm_num) (by norm_num) (by norm_num) (by norm_num) certificate_ok
  all_goals norm_num; assumption

theorem heightModel_gt {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 5 / 12)
    (hq : 0 ≤ q) (hq' : q ≤ 3 / 4) : 14361 < heightModel p q :=
  lt_trans (by norm_num : (14361 : ℝ) < 14363) (heightModel_gt_14363 hp hp' hq hq')

end FivePointEnergy.Tasks.G6.Batches.g10SharpSharp_root0_0023131
