module

public import FivePointEnergy.TaskStatements.G3
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # G3-4: B42, the vertical step with nonnegative offset (Schwartz v4, Lemmas 6.10–6.11)

Delivery for `FivePointEnergy.Tasks.G3.Task_G3_4.proof`, target path
`FivePointEnergy/Tasks/G3/Task_G3_4.lean`.

Write `p = ![(x, h), (0, l), (−x, h), (0, u)] ∈ horizontalBox` with `h ≥ 0`, offset
`S = (l + u)/2 ≥ 0`, half-length `H = (u − l)/2` and `t = S − h`. The vertical image is
`axisParameters x H`. The proof is analytic and needs no positivity certificate.

* `core`: at `s = 2` the two inverse squared chords from `(x, h)` to `(0, l)`, `(0, u)` sum to at
  least twice the image value. Their difference is `N / (4 E D₁ D₂)` with `E = x² + H²` and
  `N = T₁ + E (T₂ + T₃ + T₄)`, where `T₁ = 2(1 − x⁴)t²(3H² − x² − t²)` and `T₂, T₃` are
  nonnegative multiples of `h²`. The only signed term is `T₄ = 4(1 + x² + h²)ht(x² + t² − H²)`.
  For `t < 0` one has `|t| ≤ h` and `T₃ + T₄ ≥ 0` reduces to `3H² ≥ x² + t²`. For `t ≥ 0` with
  `x² + t² < H²` the discriminant of `T₁ + E T₃ + E T₄` as a form in `(t, h)` is nonpositive.
* The two image chords are equal, and the tangent lines of `t ↦ t^u` (Bernoulli) carry
  `A + B ≥ 2I` to `A^u + B^u ≥ 2I^u` for `u = s/2 ≥ 1` (`rpow_add_ge`).
* The point `(−x, h)` has the same two chords, which gives the second group.
-/

@[expose] public section

noncomputable section

namespace FivePointEnergy.Tasks.G3.Task_G3_4

open FivePointEnergy.TaskStatements.G3 FivePointEnergy.Contracts Real

/-! ### The inequality at `s = 2` -/

/-- The numerator `N` of the difference at `s = 2`, with `t = S − h`. -/
def numer (x h S H : ℝ) : ℝ :=
  2 * (1 - x ^ 4) * (S - h) ^ 2 * (3 * H ^ 2 - x ^ 2 - (S - h) ^ 2) +
    (x ^ 2 + H ^ 2) *
      (2 * h ^ 2 * ((x ^ 2 + (h - (S - H)) ^ 2) * (x ^ 2 + (h - (S + H)) ^ 2) +
          (1 - x ^ 2) * (x ^ 2 + H ^ 2 + (S - h) ^ 2)) +
        2 * (1 + x ^ 2 + h ^ 2) * h ^ 2 * (x ^ 2 + H ^ 2 + (S - h) ^ 2) +
        4 * (1 + x ^ 2 + h ^ 2) * h * (S - h) * (x ^ 2 + (S - h) ^ 2 - H ^ 2))

/-- Case `t < 0`: since `|t| ≤ h`, the term `T₃ + T₄` is nonnegative. -/
theorem case_neg {x h t H W : ℝ} (hh : 0 ≤ h) (hW : 0 ≤ W) (htn : t < 0) (ht1 : -h ≤ t)
    (hconv : 0 ≤ 3 * H ^ 2 - x ^ 2 - t ^ 2) :
    0 ≤ 2 * W * h ^ 2 * (x ^ 2 + H ^ 2 + t ^ 2) + 4 * W * h * t * (x ^ 2 + t ^ 2 - H ^ 2) := by
  have key : 0 ≤ h * (x ^ 2 + H ^ 2 + t ^ 2) + 2 * t * (x ^ 2 + t ^ 2 - H ^ 2) := by
    rcases le_or_gt (x ^ 2 + t ^ 2 - H ^ 2) 0 with hq | hq
    · have e1 : 0 ≤ t * (x ^ 2 + t ^ 2 - H ^ 2) := mul_nonneg_of_nonpos_of_nonpos htn.le hq
      have e2 : 0 ≤ h * (x ^ 2 + H ^ 2 + t ^ 2) := by positivity
      linarith
    · have e1 : -h * (x ^ 2 + t ^ 2 - H ^ 2) ≤ t * (x ^ 2 + t ^ 2 - H ^ 2) :=
        mul_le_mul_of_nonneg_right ht1 hq.le
      have e2 : 0 ≤ h * (3 * H ^ 2 - x ^ 2 - t ^ 2) := mul_nonneg hh hconv
      linear_combination 2 * e1 + e2
  have : 0 ≤ 2 * W * h * (h * (x ^ 2 + H ^ 2 + t ^ 2) + 2 * t * (x ^ 2 + t ^ 2 - H ^ 2)) := by
    positivity
  linear_combination this

/-- Case `x² + t² < H²`: the form `a t² + b h² − g t h` has nonpositive discriminant. -/
theorem case_disc {x h t H : ℝ} (hx1 : 416 / 512 ≤ x) (hH1 : 348 / 512 ≤ H)
    (hH2 : H ≤ 465 / 512) (hh : 0 ≤ h) (hh2 : h ≤ 16 / 512)
    (hq : x ^ 2 + t ^ 2 < H ^ 2) :
    0 ≤ 2 * (1 - x ^ 4) * t ^ 2 * (3 * H ^ 2 - x ^ 2 - t ^ 2) +
      (x ^ 2 + H ^ 2) * (2 * (1 + x ^ 2 + h ^ 2) * h ^ 2 * (x ^ 2 + H ^ 2 + t ^ 2) +
        4 * (1 + x ^ 2 + h ^ 2) * h * t * (x ^ 2 + t ^ 2 - H ^ 2)) := by
  obtain ⟨E, hE⟩ : ∃ E, E = x ^ 2 + H ^ 2 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = 1 + x ^ 2 + h ^ 2 := ⟨_, rfl⟩
  obtain ⟨q, hqdef⟩ : ∃ q, q = H ^ 2 - x ^ 2 - t ^ 2 := ⟨_, rfl⟩
  rw [← hE, ← hW]
  have hx0 : 0 ≤ x := by linarith
  have hH0 : 0 ≤ H := by linarith
  have hq0 : 0 < q := by rw [hqdef]; linarith
  have hHsq : H ^ 2 ≤ (465 / 512) ^ 2 := pow_le_pow_left₀ hH0 hH2 2
  have hHsq' : (348 / 512) ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ (by norm_num) hH1 2
  have hxsq : (416 / 512) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) hx1 2
  have hhsq : h ^ 2 ≤ (16 / 512) ^ 2 := pow_le_pow_left₀ hh hh2 2
  have hxH : x ^ 2 ≤ (465 / 512) ^ 2 := by nlinarith
  have hx4 : x ^ 4 ≤ ((465 / 512) ^ 2) ^ 2 := by
    rw [show x ^ 4 = (x ^ 2) ^ 2 by ring]
    exact pow_le_pow_left₀ (sq_nonneg x) hxH 2
  have hb1 : 3 / 10 ≤ 1 - x ^ 4 := by norm_num at hx4 ⊢; linarith
  have hb2 : 9 / 10 ≤ 3 * H ^ 2 - x ^ 2 - t ^ 2 := by norm_num at hHsq' ⊢; linarith
  have hb3 : q ≤ 17 / 100 := by rw [hqdef]; norm_num at hHsq hxsq ⊢; nlinarith
  have hb4 : W ≤ 2 := by rw [hW]; norm_num at hxH hhsq ⊢; linarith
  have hE0 : 0 < E := by rw [hE]; nlinarith
  have hW0 : 0 < W := by rw [hW]; positivity
  -- The discriminant inequality `g² ≤ 4ab`.
  have hbr : E * W * q ^ 2 ≤ (1 - x ^ 4) * (3 * H ^ 2 - x ^ 2 - t ^ 2) * (E + t ^ 2) := by
    have e1 : q ^ 2 ≤ (17 / 100) ^ 2 := pow_le_pow_left₀ hq0.le hb3 2
    have e2 : W * q ^ 2 ≤ 2 * (17 / 100) ^ 2 :=
      mul_le_mul hb4 e1 (sq_nonneg _) (by norm_num)
    have e3 : E * (W * q ^ 2) ≤ E * (2 * (17 / 100) ^ 2) := mul_le_mul_of_nonneg_left e2 hE0.le
    have e4 : (3 / 10) * (9 / 10) ≤ (1 - x ^ 4) * (3 * H ^ 2 - x ^ 2 - t ^ 2) :=
      mul_le_mul hb1 hb2 (by norm_num) (by linarith)
    have e5 : (3 / 10) * (9 / 10) * E ≤
        (1 - x ^ 4) * (3 * H ^ 2 - x ^ 2 - t ^ 2) * (E + t ^ 2) :=
      mul_le_mul e4 (by nlinarith) hE0.le (by linarith)
    nlinarith
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * (1 - x ^ 4) * (3 * H ^ 2 - x ^ 2 - t ^ 2) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 2 * E * W * (E + t ^ 2) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = 4 * E * W * q := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; nlinarith
  have hdisc : g ^ 2 ≤ 4 * a * b := by
    have : 0 ≤ 16 * E * W * ((1 - x ^ 4) * (3 * H ^ 2 - x ^ 2 - t ^ 2) * (E + t ^ 2) -
        E * W * q ^ 2) := by
      have := sub_nonneg.2 hbr
      positivity
    rw [ha, hb, hg]
    linear_combination this
  have hform : 0 ≤ a * t ^ 2 + b * h ^ 2 - g * t * h := by
    have h4 : 0 ≤ 4 * a * (a * t ^ 2 + b * h ^ 2 - g * t * h) := by
      have := mul_nonneg (sub_nonneg.2 hdisc) (sq_nonneg h)
      linear_combination sq_nonneg (2 * a * t - g * h) + this
    by_contra hneg
    push Not at hneg
    have : 4 * a * (a * t ^ 2 + b * h ^ 2 - g * t * h) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) hneg
    linarith
  have hgoal : 2 * (1 - x ^ 4) * t ^ 2 * (3 * H ^ 2 - x ^ 2 - t ^ 2) +
      E * (2 * W * h ^ 2 * (E + t ^ 2) + 4 * W * h * t * (x ^ 2 + t ^ 2 - H ^ 2)) =
      a * t ^ 2 + b * h ^ 2 - g * t * h := by
    rw [ha, hb, hg, hqdef]
    ring
  rw [hgoal]
  exact hform

/-- The numerator is nonnegative on the B42 box. -/
theorem numer_nonneg {x h S H : ℝ} (hx1 : 416 / 512 ≤ x) (hx2 : x ≤ 498 / 512)
    (hH1 : 348 / 512 ≤ H) (hH2 : H ≤ 465 / 512) (hh1 : 0 ≤ h) (hh2 : h ≤ 16 / 512)
    (hS1 : 0 ≤ S) (hS2 : S ≤ 59 / 512) : 0 ≤ numer x h S H := by
  obtain ⟨t, ht⟩ : ∃ t, t = S - h := ⟨_, rfl⟩
  have hnum : numer x h S H = 2 * (1 - x ^ 4) * t ^ 2 * (3 * H ^ 2 - x ^ 2 - t ^ 2) +
      (x ^ 2 + H ^ 2) * (2 * h ^ 2 * ((x ^ 2 + (h - (S - H)) ^ 2) * (x ^ 2 + (h - (S + H)) ^ 2) +
          (1 - x ^ 2) * (x ^ 2 + H ^ 2 + t ^ 2))) +
      (x ^ 2 + H ^ 2) * (2 * (1 + x ^ 2 + h ^ 2) * h ^ 2 * (x ^ 2 + H ^ 2 + t ^ 2) +
        4 * (1 + x ^ 2 + h ^ 2) * h * t * (x ^ 2 + t ^ 2 - H ^ 2)) := by
    rw [numer, ht]
    ring
  rw [hnum]
  have hx0 : 0 ≤ x := by linarith
  have hxsq : x ^ 2 ≤ (498 / 512) ^ 2 := pow_le_pow_left₀ hx0 hx2 2
  have hHsq : (348 / 512) ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ (by norm_num) hH1 2
  have hc0 : 0 ≤ 1 - x ^ 2 := by norm_num at hxsq; linarith
  have hx4 : 0 ≤ 1 - x ^ 4 := by
    have : 1 - x ^ 4 = (1 - x ^ 2) * (1 + x ^ 2) := by ring
    rw [this]
    positivity
  have ht1 : -h ≤ t := by rw [ht]; linarith
  have ht2 : t ≤ 59 / 512 := by rw [ht]; linarith
  have htsq : t ^ 2 ≤ (59 / 512) ^ 2 := sq_le_sq' (by linarith) ht2
  have hconv : 0 ≤ 3 * H ^ 2 - x ^ 2 - t ^ 2 := by norm_num at hxsq hHsq htsq ⊢; linarith
  have hT1 : 0 ≤ 2 * (1 - x ^ 4) * t ^ 2 * (3 * H ^ 2 - x ^ 2 - t ^ 2) := by positivity
  have hT2 : 0 ≤ (x ^ 2 + H ^ 2) * (2 * h ^ 2 *
      ((x ^ 2 + (h - (S - H)) ^ 2) * (x ^ 2 + (h - (S + H)) ^ 2) +
        (1 - x ^ 2) * (x ^ 2 + H ^ 2 + t ^ 2))) := by positivity
  rcases lt_or_ge t 0 with htn | htp
  · have h34 := case_neg hh1 (by positivity : (0 : ℝ) ≤ 1 + x ^ 2 + h ^ 2) htn ht1 hconv
    have : 0 ≤ (x ^ 2 + H ^ 2) * (2 * (1 + x ^ 2 + h ^ 2) * h ^ 2 * (x ^ 2 + H ^ 2 + t ^ 2) +
        4 * (1 + x ^ 2 + h ^ 2) * h * t * (x ^ 2 + t ^ 2 - H ^ 2)) := by positivity
    linarith
  · rcases le_or_gt (H ^ 2) (x ^ 2 + t ^ 2) with hq | hq
    · have : 0 ≤ (x ^ 2 + H ^ 2) * (2 * (1 + x ^ 2 + h ^ 2) * h ^ 2 * (x ^ 2 + H ^ 2 + t ^ 2) +
          4 * (1 + x ^ 2 + h ^ 2) * h * t * (x ^ 2 + t ^ 2 - H ^ 2)) := by
        have : 0 ≤ x ^ 2 + t ^ 2 - H ^ 2 := by linarith
        positivity
      linarith
    · have := case_disc hx1 hH1 hH2 hh1 hh2 hq
      linarith

/-- The B42 comparison at `s = 2`. -/
theorem core {x h S H : ℝ} (hx1 : 416 / 512 ≤ x) (hx2 : x ≤ 498 / 512)
    (hH1 : 348 / 512 ≤ H) (hH2 : H ≤ 465 / 512) (hh1 : 0 ≤ h) (hh2 : h ≤ 16 / 512)
    (hS1 : 0 ≤ S) (hS2 : S ≤ 59 / 512) :
    2 * ((1 + x ^ 2) * (1 + H ^ 2) / (4 * (x ^ 2 + H ^ 2))) ≤
      (1 + x ^ 2 + h ^ 2) * (1 + (S - H) ^ 2) / (4 * (x ^ 2 + (h - (S - H)) ^ 2)) +
      (1 + x ^ 2 + h ^ 2) * (1 + (S + H) ^ 2) / (4 * (x ^ 2 + (h - (S + H)) ^ 2)) := by
  have hx0 : 0 < x := by linarith
  have hE : 0 < x ^ 2 + H ^ 2 := by positivity
  have hD1 : 0 < x ^ 2 + (h - (S - H)) ^ 2 := by positivity
  have hD2 : 0 < x ^ 2 + (h - (S + H)) ^ 2 := by positivity
  have key : (1 + x ^ 2 + h ^ 2) * (1 + (S - H) ^ 2) / (4 * (x ^ 2 + (h - (S - H)) ^ 2)) +
      (1 + x ^ 2 + h ^ 2) * (1 + (S + H) ^ 2) / (4 * (x ^ 2 + (h - (S + H)) ^ 2)) -
      2 * ((1 + x ^ 2) * (1 + H ^ 2) / (4 * (x ^ 2 + H ^ 2))) =
      numer x h S H / (4 * (x ^ 2 + H ^ 2) * (x ^ 2 + (h - (S - H)) ^ 2) *
        (x ^ 2 + (h - (S + H)) ^ 2)) := by
    rw [numer]
    field_simp
    ring
  have hN := numer_nonneg hx1 hx2 hH1 hH2 hh1 hh2 hS1 hS2
  have : 0 ≤ numer x h S H / (4 * (x ^ 2 + H ^ 2) * (x ^ 2 + (h - (S - H)) ^ 2) *
      (x ^ 2 + (h - (S + H)) ^ 2)) := div_nonneg hN (by positivity)
  linarith

/-- The comparison at `s = 2` in the coordinates of `horizontalBox`. -/
theorem core_lu {x h l u : ℝ} (hx1 : 416 / 512 ≤ x) (hx2 : x ≤ 498 / 512) (hh1 : 0 ≤ h)
    (hh2 : h ≤ 16 / 512) (hl1 : -465 / 512 ≤ l) (hl2 : l ≤ -348 / 512) (hu1 : 348 / 512 ≤ u)
    (hu2 : u ≤ 465 / 512) (hσ : 0 ≤ l + u) :
    2 * ((1 + x ^ 2) * (1 + ((u - l) / 2) ^ 2) / (4 * (x ^ 2 + ((u - l) / 2) ^ 2))) ≤
      (1 + x ^ 2 + h ^ 2) * (1 + l ^ 2) / (4 * (x ^ 2 + (h - l) ^ 2)) +
      (1 + x ^ 2 + h ^ 2) * (1 + u ^ 2) / (4 * (x ^ 2 + (h - u) ^ 2)) := by
  have h := core (S := (l + u) / 2) (H := (u - l) / 2) hx1 hx2 (by linarith) (by linarith)
    hh1 hh2 (by linarith) (by linarith)
  rw [show (l + u) / 2 - (u - l) / 2 = l by ring, show (l + u) / 2 + (u - l) / 2 = u by ring] at h
  exact h

/-! ### Powers -/

/-- The tangent line of `t ↦ t ^ u` at `x > 0` lies below the graph for `u ≥ 1`. -/
theorem rpow_tangent {u x y : ℝ} (hu : 1 ≤ u) (hx : 0 < x) (hy : 0 ≤ y) :
    x ^ u + u * x ^ (u - 1) * (y - x) ≤ y ^ u := by
  have hyx : 0 ≤ y / x := div_nonneg hy hx.le
  have hb := one_add_mul_self_le_rpow_one_add (s := y / x - 1) (by linarith) hu
  rw [show 1 + (y / x - 1) = y / x by ring, div_rpow hy hx.le] at hb
  have hxu : 0 < x ^ u := rpow_pos_of_pos hx u
  rw [le_div_iff₀ hxu] at hb
  rw [rpow_sub_one hx.ne']
  calc x ^ u + u * (x ^ u / x) * (y - x) = (1 + u * (y / x - 1)) * x ^ u := by
        field_simp
    _ ≤ y ^ u := hb

/-- `A + B ≥ 2I` gives `A^u + B^u ≥ 2I^u` for `u ≥ 1`. -/
theorem rpow_add_ge {u A B I : ℝ} (hu : 1 ≤ u) (hA : 0 < A) (hB : 0 < B) (hI : 0 < I)
    (h : 2 * I ≤ A + B) : 2 * I ^ u ≤ A ^ u + B ^ u := by
  obtain ⟨m, hm⟩ : ∃ m, m = (A + B) / 2 := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; positivity
  have tA := rpow_tangent hu hm0 hA.le
  have tB := rpow_tangent hu hm0 hB.le
  have hzero : u * m ^ (u - 1) * (A - m) + u * m ^ (u - 1) * (B - m) = 0 := by
    rw [hm]
    ring
  have hIm : I ^ u ≤ m ^ u := rpow_le_rpow hI.le (by rw [hm]; linarith) (by linarith)
  linarith

/-! ### The chords of the avatar -/

theorem riesz_eq {s c : ℝ} (hs : 0 < s) (hc : 0 < c) : riesz s c = c⁻¹ ^ (s / 2) := by
  simp only [riesz, hs, ↓reduceIte]
  rw [show -s / 2 = -(s / 2) by ring, rpow_neg hc.le, inv_rpow hc.le]

/-- `1 / chordSq` of two inverse stereographic images. -/
def invChord (a b : Plane) : ℝ := (1 + ‖a‖ ^ 2) * (1 + ‖b‖ ^ 2) / (4 * dist a b ^ 2)

theorem pairEnergy_eq {s : ℝ} (hs : 0 < s) {p : Parameters} {i j : Fin 5} {a b : Plane}
    (ha : avatar p i = inverseStereo a) (hb : avatar p j = inverseStereo b)
    (hab : 0 < dist a b) : pairEnergy s p i j = invChord a b ^ (s / 2) := by
  have hD : 0 < dist a b ^ 2 := pow_pos hab 2
  rw [pairEnergy, ha, hb, chordSq_inverseStereo, riesz_eq hs (by positivity), inv_div]
  rfl

theorem invChord_plane (a b c d : ℝ) : invChord (plane a b) (plane c d) =
    (1 + (a ^ 2 + b ^ 2)) * (1 + (c ^ 2 + d ^ 2)) / (4 * ((a - c) ^ 2 + (b - d) ^ 2)) := by
  rw [invChord, plane_norm_sq, plane_norm_sq, dist_eq_norm, plane_sub_norm_sq]
  simp only [plane_zero, plane_one]

theorem dist_plane_pos {a b c d : ℝ} (ha : a ≠ c) : 0 < dist (plane a b) (plane c d) := by
  rw [dist_eq_norm, ← sq_lt_sq₀ (le_refl 0) (norm_nonneg _), plane_sub_norm_sq]
  simp only [plane_zero, plane_one]
  have : 0 < (a - c) ^ 2 := by
    have : a - c ≠ 0 := sub_ne_zero.2 ha
    positivity
  nlinarith [sq_nonneg (b - d)]

/-! ### The delivery -/

/-- G3-4: B42 on the nonnegative-offset half, for every `s ≥ 2`. -/
theorem proof : FivePointEnergy.TaskStatements.G3.G3_4 := by
  intro p hp hh hσ s hs
  obtain ⟨x, h, l, u, hx, hh', hl, hu, rfl⟩ := hp
  simp only [Set.mem_Icc] at hx hh' hl hu
  simp only [Matrix.cons_val, plane_one] at hh hσ
  have hs0 : 0 < s := by linarith
  have hu1 : 1 ≤ s / 2 := by linarith
  have hx0 : 0 < x := by linarith [hx.1]
  have hxne : x ≠ 0 := hx0.ne'
  have hvert : verticalStep ![plane x h, plane 0 l, plane (-x) h, plane 0 u] =
      axisParameters x ((u - l) / 2) := by
    simp [verticalStep]
  rw [hvert]
  -- The pair energies of the source and of the image.
  have hp0 : avatar ![plane x h, plane 0 l, plane (-x) h, plane 0 u] 0 =
      inverseStereo (plane x h) := avatar_castSucc _ 0
  have hp1 : avatar ![plane x h, plane 0 l, plane (-x) h, plane 0 u] 1 =
      inverseStereo (plane 0 l) := avatar_castSucc _ 1
  have hp2 : avatar ![plane x h, plane 0 l, plane (-x) h, plane 0 u] 2 =
      inverseStereo (plane (-x) h) := avatar_castSucc _ 2
  have hp3 : avatar ![plane x h, plane 0 l, plane (-x) h, plane 0 u] 3 =
      inverseStereo (plane 0 u) := avatar_castSucc _ 3
  have hq0 : avatar (axisParameters x ((u - l) / 2)) 0 = inverseStereo (plane x 0) :=
    avatar_castSucc _ 0
  have hq1 : avatar (axisParameters x ((u - l) / 2)) 1 =
      inverseStereo (plane 0 (-((u - l) / 2))) := avatar_castSucc _ 1
  have hq2 : avatar (axisParameters x ((u - l) / 2)) 2 = inverseStereo (plane (-x) 0) :=
    avatar_castSucc _ 2
  have hq3 : avatar (axisParameters x ((u - l) / 2)) 3 =
      inverseStereo (plane 0 ((u - l) / 2)) := avatar_castSucc _ 3
  have hnx : -x ≠ 0 := neg_ne_zero.2 hxne
  have core := core_lu (x := x) (h := h) (l := l) (u := u) (by linarith [hx.1])
    (by linarith [hx.2]) hh (by linarith [hh'.2])
    (by linarith [hl.1]) (by linarith [hl.2]) (by linarith [hu.1]) (by linarith [hu.2]) hσ
  have vA : invChord (plane x h) (plane 0 l) =
      (1 + x ^ 2 + h ^ 2) * (1 + l ^ 2) / (4 * (x ^ 2 + (h - l) ^ 2)) := by
    rw [invChord_plane]; ring
  have vB : invChord (plane x h) (plane 0 u) =
      (1 + x ^ 2 + h ^ 2) * (1 + u ^ 2) / (4 * (x ^ 2 + (h - u) ^ 2)) := by
    rw [invChord_plane]; ring
  have vA' : invChord (plane (-x) h) (plane 0 l) =
      (1 + x ^ 2 + h ^ 2) * (1 + l ^ 2) / (4 * (x ^ 2 + (h - l) ^ 2)) := by
    rw [invChord_plane]; ring
  have vB' : invChord (plane (-x) h) (plane 0 u) =
      (1 + x ^ 2 + h ^ 2) * (1 + u ^ 2) / (4 * (x ^ 2 + (h - u) ^ 2)) := by
    rw [invChord_plane]; ring
  have vI : ∀ c : ℝ, c = x ∨ c = -x → ∀ e : ℝ, e = (u - l) / 2 ∨ e = -((u - l) / 2) →
      invChord (plane c 0) (plane 0 e) =
        (1 + x ^ 2) * (1 + ((u - l) / 2) ^ 2) / (4 * (x ^ 2 + ((u - l) / 2) ^ 2)) := by
    rintro c (rfl | rfl) e (rfl | rfl) <;> rw [invChord_plane] <;> ring
  have hApos : 0 < (1 + x ^ 2 + h ^ 2) * (1 + l ^ 2) / (4 * (x ^ 2 + (h - l) ^ 2)) := by
    positivity
  have hBpos : 0 < (1 + x ^ 2 + h ^ 2) * (1 + u ^ 2) / (4 * (x ^ 2 + (h - u) ^ 2)) := by
    positivity
  have hIpos : 0 < (1 + x ^ 2) * (1 + ((u - l) / 2) ^ 2) / (4 * (x ^ 2 + ((u - l) / 2) ^ 2)) := by
    positivity
  have hpow := rpow_add_ge hu1 hApos hBpos hIpos core
  simp only [crossEnergy]
  rw [pairEnergy_eq hs0 hp0 hp1 (dist_plane_pos hxne),
    pairEnergy_eq hs0 hp0 hp3 (dist_plane_pos hxne),
    pairEnergy_eq hs0 hp2 hp1 (dist_plane_pos hnx), pairEnergy_eq hs0 hp2 hp3 (dist_plane_pos hnx),
    pairEnergy_eq hs0 hq0 hq1 (dist_plane_pos hxne),
    pairEnergy_eq hs0 hq0 hq3 (dist_plane_pos hxne),
    pairEnergy_eq hs0 hq2 hq1 (dist_plane_pos hnx), pairEnergy_eq hs0 hq2 hq3 (dist_plane_pos hnx),
    vA, vB, vA', vB', vI x (Or.inl rfl) _ (Or.inr rfl), vI x (Or.inl rfl) _ (Or.inl rfl),
    vI (-x) (Or.inr rfl) _ (Or.inr rfl), vI (-x) (Or.inr rfl) _ (Or.inl rfl)]
  constructor <;> linarith

end FivePointEnergy.Tasks.G3.Task_G3_4
