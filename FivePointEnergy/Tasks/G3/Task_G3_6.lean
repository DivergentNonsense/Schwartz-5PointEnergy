module

public import FivePointEnergy.TaskStatements.G3
public import FivePointEnergy.Tasks.G3.Task_G3_2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # G3-6: B43, the vertical step with nonpositive offset (Schwartz v4, Lemma 6.12)

Delivery for `FivePointEnergy.Tasks.G3.Task_G3_6.proof`, target path
`FivePointEnergy/Tasks/G3/Task_G3_6.lean`. The proof is analytic and does not use the registered
coefficient-compression and derivative certificates.

Write `p = ![(x, h), (0, l), (−x, h), (0, u)] ∈ horizontalBox` with `h ≥ 0` and offset
`(l + u)/2 ≤ 0`. Put `H = (u − l)/2` and `τ = h − (l + u)/2`, so that `τ ≥ h ≥ 0`,
`l = h − τ − H` and `u = h − τ + H`. Let `A`, `B` be the inverse squared chords from `(x, h)` to
`(0, l)`, `(0, u)`, and `I` the common value of the two image chords.

* For a negative offset `A + B ≥ 2I` can fail, so the comparison uses sixth powers. By Taylor's
  formula with a nonnegative remainder, the second-order condition
  `I (A + B − 2I) + (6/5)(A − B)² ≥ 0` together with `|A − B| ≤ (2/11) I` gives
  `A⁶ + B⁶ ≥ 2 I⁶` (`sixth`).
* After clearing denominators the second-order condition reads `Q ≥ 0` for a quadratic form
  `Q = α τ² + β τ h + γ h²` (`second_order`, `Q_nonneg`). With `u ≥ 348/512`, that is
  `τ ≤ H − 332/512`, the range of `H` is split into three parts. On each part a fixed `κ` gives
  `(1 − x²) Q = a₁ ((1 − x²) τ − κ h)² + 2 (1 − x²) Φ₁ τ h + Φ₂ h²` (`quad_nonneg`), and
  `Φ₁, Φ₂ ≥ 0` reduce by monotone estimates to inequalities in `(x², H²)` (`psi1`, `psi2`).
* `A − B = −W H R / (D₁ D₂)` with an explicit `R ≥ 0`, which gives the bound for `|A − B|`
  (`diff_bound`).
* The tangent lines of `t ↦ t^u` carry `A⁶ + B⁶ ≥ 2 I⁶` to every `s ≥ 12` (`pow_transfer`), and the
  point `(−x, h)` has the same two chords.
-/

@[expose] public section

noncomputable section

namespace FivePointEnergy.Tasks.G3.Task_G3_6

open FivePointEnergy.TaskStatements.G3 FivePointEnergy.Contracts Real

/-! ### From a second-order condition to sixth powers -/

/-- Taylor's formula for `Z ↦ Z⁶` at `I` to third order, with a nonnegative remainder. -/
theorem taylor_six (I Z : ℝ) :
    I ^ 6 + 6 * I ^ 5 * (Z - I) + 15 * I ^ 4 * (Z - I) ^ 2 + 20 * I ^ 3 * (Z - I) ^ 3 ≤ Z ^ 6 := by
  have : 0 ≤ (Z - I) ^ 4 * ((Z - I + 3 * I) ^ 2 + 6 * I ^ 2) := by positivity
  linear_combination this

/-- The second-order condition and a bound for `|A − B|` give `A⁶ + B⁶ ≥ 2 I⁶`. -/
theorem sixth {A B I : ℝ} (hI : 0 < I) (hmain : 0 ≤ I * (A + B - 2 * I) + 6 / 5 * (A - B) ^ 2)
    (hd : (A - B) ^ 2 ≤ I ^ 2 / 30) : 2 * I ^ 6 ≤ A ^ 6 + B ^ 6 := by
  obtain ⟨w, hw⟩ : ∃ w, w = I * (A + B - 2 * I) := ⟨_, rfl⟩
  obtain ⟨d, hd'⟩ : ∃ d, d = A - B := ⟨_, rfl⟩
  rw [← hw, ← hd'] at hmain
  rw [← hd'] at hd
  have hP : 0 ≤ 6 * I ^ 4 * w + 15 / 2 * I ^ 2 * w ^ 2 + 15 / 2 * I ^ 4 * d ^ 2 + 5 * w ^ 3 +
      15 * I ^ 2 * w * d ^ 2 := by
    rcases le_or_gt 0 w with hw0 | hw0
    · positivity
    · have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
      have hwl : -(6 / 5 * d ^ 2) ≤ w := by linarith
      have hw2 : w ^ 2 ≤ (6 / 5 * d ^ 2) ^ 2 := sq_le_sq' hwl (by linarith)
      have hw3 : -(6 / 5 * d ^ 2) * (6 / 5 * d ^ 2) ^ 2 ≤ w ^ 3 := by
        have e1 : -(6 / 5 * d ^ 2) * w ^ 2 ≤ w * w ^ 2 :=
          mul_le_mul_of_nonneg_right hwl (sq_nonneg w)
        have e2 : -(6 / 5 * d ^ 2) * (6 / 5 * d ^ 2) ^ 2 ≤ -(6 / 5 * d ^ 2) * w ^ 2 :=
          mul_le_mul_of_nonpos_left hw2 (by linarith)
        have e3 : w * w ^ 2 = w ^ 3 := by ring
        linarith
      have hu : 0 ≤ w + 6 / 5 * d ^ 2 := by linarith
      have hI2 : 0 ≤ I ^ 2 := sq_nonneg I
      have k1 : 0 ≤ (w + 6 / 5 * d ^ 2) * (6 * I ^ 4 - 3 * I ^ 2 * d ^ 2) := by
        apply mul_nonneg hu
        have : I ^ 2 * d ^ 2 ≤ I ^ 2 * (I ^ 2 / 30) := mul_le_mul_of_nonneg_left hd hI2
        nlinarith
      have k2 : 0 ≤ d ^ 2 * (3 / 10 * I ^ 4 - 36 / 5 * I ^ 2 * d ^ 2 - 216 / 25 * d ^ 4) := by
        apply mul_nonneg hd2
        have e1 : I ^ 2 * d ^ 2 ≤ I ^ 2 * (I ^ 2 / 30) := mul_le_mul_of_nonneg_left hd hI2
        have e2 : d ^ 4 ≤ (I ^ 2 / 30) ^ 2 := by
          rw [show d ^ 4 = (d ^ 2) ^ 2 by ring]
          exact pow_le_pow_left₀ hd2 hd 2
        nlinarith
      have k3 : 0 ≤ I ^ 2 * (w + 6 / 5 * d ^ 2) ^ 2 := by positivity
      linear_combination k1 + 15 / 2 * k3 + k2 + 5 * hw3
  rw [hw, hd'] at hP
  linear_combination taylor_six I A + taylor_six I B + hP

/-! ### A quadratic form with a prescribed completion of the square -/

/-- If `a ≥ 0`, `b + 2κa ≥ 0` and `eg − κ²a ≥ 0`, the form `e a τ² + b τ h + g h²` is
nonnegative for `τ, h ≥ 0`. -/
theorem quad_nonneg {e a b g τ h κ : ℝ} (he : 0 < e) (ha : 0 ≤ a) (h1 : 0 ≤ b + 2 * κ * a)
    (h2 : 0 ≤ e * g - κ ^ 2 * a) (hτ : 0 ≤ τ) (hh : 0 ≤ h) :
    0 ≤ e * a * τ ^ 2 + b * τ * h + g * h ^ 2 := by
  have t1 : 0 ≤ a * (e * τ - κ * h) ^ 2 := mul_nonneg ha (sq_nonneg _)
  have t2 : 0 ≤ e * (b + 2 * κ * a) * τ * h :=
    mul_nonneg (mul_nonneg (mul_nonneg he.le h1) hτ) hh
  have t3 : 0 ≤ (e * g - κ ^ 2 * a) * h ^ 2 := mul_nonneg h2 (sq_nonneg h)
  have key : 0 ≤ e * (e * a * τ ^ 2 + b * τ * h + g * h ^ 2) := by
    linear_combination t1 + t2 + t3
  exact (mul_nonneg_iff_of_pos_left he).1 key

/-! ### The two coefficient conditions

The coordinates are `p = x²`, `q = H²`, `t2 = τ²` and `h2 = h²`, with
`D = (x² + (H + τ)²)(x² + (H − τ)²)` and `E' = x² + H² − τ(τ − h)`. -/

/-- The coefficient `(b + 2κa)/2` of the cross term after completing the square. -/
def phi1 (p q t2 h2 D E' κ : ℝ) : ℝ :=
  2 * ((1 + p) * (1 + q) * D) *
      (κ * (1 + p) * (3 * q - p - t2) - (p + q) * (1 + p + h2) * (p + t2 - q)) +
    96 / 5 * (p + q) ^ 2 * (1 + p + h2) ^ 2 * q * (1 - p) * (κ + E')

/-- The coefficient `eg − κ²a` of `h²` after completing the square. -/
def phi2 (p q t2 h2 D E' κ : ℝ) : ℝ :=
  2 * ((1 + p) * (1 + q) * D) *
      ((1 - p) * (p + q) * (D + (2 + h2) * (p + q + t2)) - κ ^ 2 * (1 + p) * (3 * q - p - t2)) +
    96 / 5 * (p + q) ^ 2 * (1 + p + h2) ^ 2 * q * (1 - p) * (E' ^ 2 - κ ^ 2)

/-- The two-variable lower bound for `phi1` with `τ² ≤ T` and `h² ≤ 1/1024`. -/
def psi1 (p q T κ : ℝ) : ℝ :=
  (1 + q) * (1 + T) * (κ * (3 * q - p - T) - (p + q) * (1 + 1 / 1024) * (p + T - q)) +
    48 / 5 * q * (1 - p) * (κ + p + q - T)

/-- The two-variable lower bound for `phi2` with `τ² ≤ T`. -/
def psi2 (p q T κ : ℝ) : ℝ :=
  (1 + q) * (1 + T) * ((1 - p) * (p + q) * ((p + q) ^ 2 + 2 * (p + q) - T) -
      κ ^ 2 * (1 + p) * (3 * q - p)) +
    48 / 5 * (1 + p) * q * (1 - p) * ((p + q - T) ^ 2 - κ ^ 2)

/-- `Φ₁ ≥ 0`: bound `D`, `W = 1 + p + h2` and `E'`, then `τ² ≤ T` and `h² ≤ 1/1024`. -/
theorem phi1_nonneg {p q t2 h2 D E' κ T : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q)
    (ht0 : 0 ≤ t2) (htT : t2 ≤ T) (hh0 : 0 ≤ h2) (hh1 : h2 ≤ 1 / 1024) (hκ : 0 ≤ κ)
    (hconv : 0 ≤ 3 * q - p - t2) (hD0 : 0 ≤ D) (hD1 : D ≤ (p + q) ^ 2 * (1 + t2))
    (hE' : p + q - t2 ≤ E') (hET : 0 ≤ p + q - T) (hpsi : 0 ≤ psi1 p q T κ) :
    0 ≤ phi1 p q t2 h2 D E' κ := by
  unfold phi1
  unfold psi1 at hpsi
  obtain ⟨B, hB⟩ : ∃ B, B = κ * (1 + p) * (3 * q - p - t2) -
      (p + q) * (1 + p + h2) * (p + t2 - q) := ⟨_, rfl⟩
  rw [← hB]
  have hp1' : 0 ≤ 1 - p := by linarith
  have hE0 : 0 ≤ p + q := by linarith
  have hM0 : 0 ≤ (1 + p) * (1 + q) * D := by positivity
  have hK0 : 0 ≤ 96 / 5 * (p + q) ^ 2 * (1 + p + h2) ^ 2 * q * (1 - p) := by positivity
  have hκE : 0 ≤ κ + E' := by linarith
  rcases le_or_gt 0 B with hB0 | hB0
  · have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hM0) hB0
    have := mul_nonneg hK0 hκE
    linarith
  -- `B < 0` forces `p + t2 > q`.
  have hpos : 0 < p + t2 - q := by
    by_contra hc
    push Not at hc
    have e1 : 0 ≤ κ * (1 + p) * (3 * q - p - t2) := by positivity
    have e2 : (p + q) * (1 + p + h2) * (p + t2 - q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
    linarith
  obtain ⟨Bm, hBm⟩ : ∃ Bm, Bm = κ * (3 * q - p - t2) - (p + q) * (1 + h2) * (p + t2 - q) :=
    ⟨_, rfl⟩
  have hBBm : (1 + p) * Bm ≤ B := by
    have : 0 ≤ p * h2 * ((p + q) * (p + t2 - q)) :=
      mul_nonneg (mul_nonneg hp0 hh0) (mul_nonneg hE0 hpos.le)
    rw [hB, hBm]
    linear_combination this
  -- Replace `D`, `W = 1 + p + h2` and `E'` by their bounds.
  have hMp : (1 + p) * (1 + q) * D ≤ (1 + p) * (1 + q) * ((p + q) ^ 2 * (1 + t2)) :=
    mul_le_mul_of_nonneg_left hD1 (by positivity)
  have s1 : 2 * ((1 + p) * (1 + q) * ((p + q) ^ 2 * (1 + t2))) * B ≤
      2 * ((1 + p) * (1 + q) * D) * B := by
    have := mul_le_mul_of_nonpos_right hMp hB0.le
    linarith
  have s2 : 2 * ((1 + p) * (1 + q) * ((p + q) ^ 2 * (1 + t2))) * ((1 + p) * Bm) ≤
      2 * ((1 + p) * (1 + q) * ((p + q) ^ 2 * (1 + t2))) * B :=
    mul_le_mul_of_nonneg_left hBBm (by positivity)
  have s3 : 96 / 5 * (p + q) ^ 2 * (1 + p) ^ 2 * q * (1 - p) * (κ + (p + q - t2)) ≤
      96 / 5 * (p + q) ^ 2 * (1 + p + h2) ^ 2 * q * (1 - p) * (κ + E') := by
    have e1 : (1 + p) ^ 2 ≤ (1 + p + h2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have e2 : 96 / 5 * (p + q) ^ 2 * (1 + p) ^ 2 * q * (1 - p) ≤
        96 / 5 * (p + q) ^ 2 * (1 + p + h2) ^ 2 * q * (1 - p) := by gcongr
    exact mul_le_mul e2 (by linarith) (by linarith) hK0
  -- The two-variable bound.
  have hψ : 0 ≤ (1 + q) * (1 + t2) * Bm + 48 / 5 * q * (1 - p) * (κ + p + q - t2) := by
    have hlast : 0 ≤ 48 / 5 * q * (1 - p) * (κ + p + q - t2) := by
      have : 0 ≤ κ + p + q - t2 := by linarith
      positivity
    rcases le_or_gt 0 Bm with hBm0 | hBm0
    · have := mul_nonneg (by positivity : (0 : ℝ) ≤ (1 + q) * (1 + t2)) hBm0
      linarith
    have hBmT : κ * (3 * q - p - T) - (p + q) * (1 + 1 / 1024) * (p + T - q) ≤ Bm := by
      have e1 : (p + q) * (1 + h2) * (p + t2 - q) ≤ (p + q) * (1 + 1 / 1024) * (p + T - q) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hE0) (by linarith) hpos.le
          (by positivity)
      have e2 : κ * (3 * q - p - T) ≤ κ * (3 * q - p - t2) :=
        mul_le_mul_of_nonneg_left (by linarith) hκ
      rw [hBm]
      linarith
    have e2 : (1 + T) * Bm ≤ (1 + t2) * Bm := mul_le_mul_of_nonpos_right (by linarith) hBm0.le
    have e3 : (1 + T) * (κ * (3 * q - p - T) - (p + q) * (1 + 1 / 1024) * (p + T - q)) ≤
        (1 + T) * Bm := mul_le_mul_of_nonneg_left hBmT (by linarith)
    have e4 : (1 + q) * ((1 + T) * (κ * (3 * q - p - T) -
        (p + q) * (1 + 1 / 1024) * (p + T - q))) ≤ (1 + q) * ((1 + t2) * Bm) :=
      mul_le_mul_of_nonneg_left (e3.trans e2) (by linarith)
    have e5 : 48 / 5 * q * (1 - p) * (κ + p + q - T) ≤ 48 / 5 * q * (1 - p) * (κ + p + q - t2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hfin : 2 * ((1 + p) * (1 + q) * ((p + q) ^ 2 * (1 + t2))) * ((1 + p) * Bm) +
      96 / 5 * (p + q) ^ 2 * (1 + p) ^ 2 * q * (1 - p) * (κ + (p + q - t2)) =
      2 * (1 + p) ^ 2 * (p + q) ^ 2 *
        ((1 + q) * (1 + t2) * Bm + 48 / 5 * q * (1 - p) * (κ + p + q - t2)) := by ring
  have : 0 ≤ 2 * (1 + p) ^ 2 * (p + q) ^ 2 *
      ((1 + q) * (1 + t2) * Bm + 48 / 5 * q * (1 - p) * (κ + p + q - t2)) :=
    mul_nonneg (by positivity) hψ
  linarith

/-- `Φ₂ ≥ 0`: bound `D`, `W = 1 + p + h2` and `E'`, then `τ² ≤ T`. -/
theorem phi2_nonneg {p q t2 h2 D E' κ T : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q)
    (ht0 : 0 ≤ t2) (htT : t2 ≤ T) (hh0 : 0 ≤ h2) (hκ : 0 ≤ κ) (hD : 0 ≤ D)
    (hD0 : (p + q) ^ 2 - t2 ≤ D) (hD1 : D ≤ (p + q) ^ 2 * (1 + t2)) (hE' : p + q - t2 ≤ E')
    (hET : κ ≤ p + q - T) (hpsi : 0 ≤ psi2 p q T κ) :
    0 ≤ phi2 p q t2 h2 D E' κ := by
  unfold phi2
  unfold psi2 at hpsi
  obtain ⟨B, hB⟩ : ∃ B, B = (1 - p) * (p + q) * (D + (2 + h2) * (p + q + t2)) -
      κ ^ 2 * (1 + p) * (3 * q - p - t2) := ⟨_, rfl⟩
  rw [← hB]
  have hp1' : 0 ≤ 1 - p := by linarith
  have hE0 : 0 ≤ p + q := by linarith
  have hM0 : 0 ≤ (1 + p) * (1 + q) * D := by positivity
  have hK0 : 0 ≤ 96 / 5 * (p + q) ^ 2 * (1 + p + h2) ^ 2 * q * (1 - p) := by positivity
  have hEκ : κ ^ 2 ≤ (p + q - t2) ^ 2 := pow_le_pow_left₀ hκ (by linarith) 2
  have hEE : (p + q - t2) ^ 2 ≤ E' ^ 2 := pow_le_pow_left₀ (by linarith) hE' 2
  rcases le_or_gt 0 B with hB0 | hB0
  · have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hM0) hB0
    have := mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ E' ^ 2 - κ ^ 2)
    linarith
  obtain ⟨Bm, hBm⟩ : ∃ Bm, Bm = (1 - p) * (p + q) * ((p + q) ^ 2 + 2 * (p + q) - t2) -
      κ ^ 2 * (1 + p) * (3 * q - p) := ⟨_, rfl⟩
  have hBBm : Bm ≤ B := by
    have e1 : (p + q) ^ 2 + 2 * (p + q) - t2 ≤ D + (2 + h2) * (p + q + t2) := by
      have : 0 ≤ h2 * (p + q + t2) := by positivity
      linear_combination hD0 + 2 * ht0 + this
    have e2 : (1 - p) * (p + q) * ((p + q) ^ 2 + 2 * (p + q) - t2) ≤
        (1 - p) * (p + q) * (D + (2 + h2) * (p + q + t2)) :=
      mul_le_mul_of_nonneg_left e1 (by positivity)
    have e3 : κ ^ 2 * (1 + p) * (3 * q - p - t2) ≤ κ ^ 2 * (1 + p) * (3 * q - p) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [hB, hBm]
    linarith
  have hMp : (1 + p) * (1 + q) * D ≤ (1 + p) * (1 + q) * ((p + q) ^ 2 * (1 + t2)) :=
    mul_le_mul_of_nonneg_left hD1 (by positivity)
  have s1 : 2 * ((1 + p) * (1 + q) * ((p + q) ^ 2 * (1 + t2))) * B ≤
      2 * ((1 + p) * (1 + q) * D) * B := by
    have := mul_le_mul_of_nonpos_right hMp hB0.le
    linarith
  have s2 : 2 * ((1 + p) * (1 + q) * ((p + q) ^ 2 * (1 + t2))) * Bm ≤
      2 * ((1 + p) * (1 + q) * ((p + q) ^ 2 * (1 + t2))) * B :=
    mul_le_mul_of_nonneg_left hBBm (by positivity)
  have s3 : 96 / 5 * (p + q) ^ 2 * (1 + p) ^ 2 * q * (1 - p) * ((p + q - t2) ^ 2 - κ ^ 2) ≤
      96 / 5 * (p + q) ^ 2 * (1 + p + h2) ^ 2 * q * (1 - p) * (E' ^ 2 - κ ^ 2) := by
    have e1 : (1 + p) ^ 2 ≤ (1 + p + h2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have e2 : 96 / 5 * (p + q) ^ 2 * (1 + p) ^ 2 * q * (1 - p) ≤
        96 / 5 * (p + q) ^ 2 * (1 + p + h2) ^ 2 * q * (1 - p) := by gcongr
    exact mul_le_mul e2 (by linarith) (by linarith) hK0
  have hψ : 0 ≤ (1 + q) * (1 + t2) * Bm +
      48 / 5 * (1 + p) * q * (1 - p) * ((p + q - t2) ^ 2 - κ ^ 2) := by
    have hlast : 0 ≤ 48 / 5 * (1 + p) * q * (1 - p) * ((p + q - t2) ^ 2 - κ ^ 2) := by
      have : 0 ≤ (p + q - t2) ^ 2 - κ ^ 2 := by linarith
      positivity
    rcases le_or_gt 0 Bm with hBm0 | hBm0
    · have := mul_nonneg (by positivity : (0 : ℝ) ≤ (1 + q) * (1 + t2)) hBm0
      linarith
    have hBmT : (1 - p) * (p + q) * ((p + q) ^ 2 + 2 * (p + q) - T) -
        κ ^ 2 * (1 + p) * (3 * q - p) ≤ Bm := by
      have : (1 - p) * (p + q) * ((p + q) ^ 2 + 2 * (p + q) - T) ≤
          (1 - p) * (p + q) * ((p + q) ^ 2 + 2 * (p + q) - t2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      rw [hBm]
      linarith
    have e2 : (1 + T) * Bm ≤ (1 + t2) * Bm := mul_le_mul_of_nonpos_right (by linarith) hBm0.le
    have e3 : (1 + T) * ((1 - p) * (p + q) * ((p + q) ^ 2 + 2 * (p + q) - T) -
        κ ^ 2 * (1 + p) * (3 * q - p)) ≤ (1 + T) * Bm :=
      mul_le_mul_of_nonneg_left hBmT (by linarith)
    have e4 : (1 + q) * ((1 + T) * ((1 - p) * (p + q) * ((p + q) ^ 2 + 2 * (p + q) - T) -
        κ ^ 2 * (1 + p) * (3 * q - p))) ≤ (1 + q) * ((1 + t2) * Bm) :=
      mul_le_mul_of_nonneg_left (e3.trans e2) (by linarith)
    have e5 : (p + q - T) ^ 2 ≤ (p + q - t2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have e6 : 48 / 5 * (1 + p) * q * (1 - p) * ((p + q - T) ^ 2 - κ ^ 2) ≤
        48 / 5 * (1 + p) * q * (1 - p) * ((p + q - t2) ^ 2 - κ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hfin : 2 * ((1 + p) * (1 + q) * ((p + q) ^ 2 * (1 + t2))) * Bm +
      96 / 5 * (p + q) ^ 2 * (1 + p) ^ 2 * q * (1 - p) * ((p + q - t2) ^ 2 - κ ^ 2) =
      2 * (1 + p) * (p + q) ^ 2 * ((1 + q) * (1 + t2) * Bm +
        48 / 5 * (1 + p) * q * (1 - p) * ((p + q - t2) ^ 2 - κ ^ 2)) := by ring
  have : 0 ≤ 2 * (1 + p) * (p + q) ^ 2 * ((1 + q) * (1 + t2) * Bm +
      48 / 5 * (1 + p) * q * (1 - p) * ((p + q - t2) ^ 2 - κ ^ 2)) :=
    mul_nonneg (by positivity) hψ
  linarith

/-! ### The two-variable inequalities on the three ranges of `H`

On `H ∈ [348, 357]/512`, `[357, 375]/512` and `[375, 465]/512` the constraint `τ ≤ H − 332/512`
gives `τ ≤ 25/512`, `43/512` and `149/1024`, and `κ` is `17/20`, `7/10` and `3/5`. -/

section Ranges

variable {p q : ℝ} (a1 : 0 ≤ p - (416 / 512) ^ 2) (a2 : 0 ≤ (498 / 512) ^ 2 - p)

include a1 a2

theorem psi1_r1 (b1 : 0 ≤ q - (348 / 512) ^ 2) :
    0 ≤ psi1 p q ((25 / 512) ^ 2) (17 / 20) := by
  unfold psi1
  nlinarith [mul_nonneg a2 b1, mul_nonneg a1 a2, mul_nonneg (mul_nonneg a2 b1) b1,
    mul_nonneg (mul_nonneg a2 a2) b1, mul_nonneg (mul_nonneg a2 b1) a1, mul_nonneg a2 a2,
    mul_nonneg b1 b1, mul_nonneg (mul_nonneg a2 a2) a2, mul_nonneg (mul_nonneg b1 b1) b1]

theorem psi2_r1 (b1 : 0 ≤ q - (348 / 512) ^ 2) (b2 : 0 ≤ (357 / 512) ^ 2 - q) :
    0 ≤ psi2 p q ((25 / 512) ^ 2) (17 / 20) := by
  unfold psi2
  nlinarith [mul_nonneg a2 b1, mul_nonneg a1 a2, mul_nonneg b1 b2,
    mul_nonneg (mul_nonneg a2 b1) b1, mul_nonneg (mul_nonneg a2 a2) b1,
    mul_nonneg (mul_nonneg a2 b1) a1, mul_nonneg a2 a2, mul_nonneg b1 b1,
    mul_nonneg (mul_nonneg a2 a2) a2, mul_nonneg (mul_nonneg b1 b1) b1,
    mul_nonneg (mul_nonneg a2 b1) b2, mul_nonneg (mul_nonneg a2 a2) b2]

theorem psi1_r2 (b1 : 0 ≤ q - (357 / 512) ^ 2) :
    0 ≤ psi1 p q ((43 / 512) ^ 2) (7 / 10) := by
  unfold psi1
  nlinarith [mul_nonneg a2 b1, mul_nonneg a1 a2, mul_nonneg (mul_nonneg a2 b1) b1,
    mul_nonneg (mul_nonneg a2 a2) b1, mul_nonneg (mul_nonneg a2 b1) a1, mul_nonneg a2 a2,
    mul_nonneg b1 b1, mul_nonneg (mul_nonneg a2 a2) a2, mul_nonneg (mul_nonneg b1 b1) b1]

theorem psi2_r2 (b1 : 0 ≤ q - (357 / 512) ^ 2) (b2 : 0 ≤ (375 / 512) ^ 2 - q) :
    0 ≤ psi2 p q ((43 / 512) ^ 2) (7 / 10) := by
  unfold psi2
  nlinarith [mul_nonneg a2 b1, mul_nonneg a1 a2, mul_nonneg b1 b2,
    mul_nonneg (mul_nonneg a2 b1) b1, mul_nonneg (mul_nonneg a2 a2) b1,
    mul_nonneg (mul_nonneg a2 b1) a1, mul_nonneg a2 a2, mul_nonneg b1 b1,
    mul_nonneg (mul_nonneg a2 a2) a2, mul_nonneg (mul_nonneg b1 b1) b1,
    mul_nonneg (mul_nonneg a2 b1) b2, mul_nonneg (mul_nonneg a2 a2) b2]

theorem psi1_r3 (b1 : 0 ≤ q - (375 / 512) ^ 2) :
    0 ≤ psi1 p q ((149 / 1024) ^ 2) (3 / 5) := by
  unfold psi1
  nlinarith [mul_nonneg a2 b1, mul_nonneg a1 a2, mul_nonneg (mul_nonneg a2 b1) b1,
    mul_nonneg (mul_nonneg a2 a2) b1, mul_nonneg (mul_nonneg a2 b1) a1, mul_nonneg a2 a2,
    mul_nonneg b1 b1, mul_nonneg (mul_nonneg a2 a2) a2, mul_nonneg (mul_nonneg b1 b1) b1]

theorem psi2_r3 (b1 : 0 ≤ q - (375 / 512) ^ 2) (b2 : 0 ≤ (465 / 512) ^ 2 - q) :
    0 ≤ psi2 p q ((149 / 1024) ^ 2) (3 / 5) := by
  unfold psi2
  nlinarith [mul_nonneg a2 b1, mul_nonneg a1 a2, mul_nonneg b1 b2,
    mul_nonneg (mul_nonneg a2 b1) b1, mul_nonneg (mul_nonneg a2 a2) b1,
    mul_nonneg (mul_nonneg a2 b1) a1, mul_nonneg a2 a2, mul_nonneg b1 b1,
    mul_nonneg (mul_nonneg a2 a2) a2, mul_nonneg (mul_nonneg b1 b1) b1,
    mul_nonneg (mul_nonneg a2 b1) b2, mul_nonneg (mul_nonneg a2 a2) b2]

end Ranges

/-! ### The chords and the second-order condition -/

/-- The inverse squared chord from `(x, h)` to `(0, l)` with `l = h − τ − H`. -/
def chA (x h H τ : ℝ) : ℝ :=
  (1 + x ^ 2 + h ^ 2) * (1 + (h - τ - H) ^ 2) / (4 * (x ^ 2 + (H + τ) ^ 2))

/-- The inverse squared chord from `(x, h)` to `(0, u)` with `u = h − τ + H`. -/
def chB (x h H τ : ℝ) : ℝ :=
  (1 + x ^ 2 + h ^ 2) * (1 + (h - τ + H) ^ 2) / (4 * (x ^ 2 + (H - τ) ^ 2))

/-- The common value of the two image chords from `(x, 0)` to `(0, ±H)`. -/
def chI (x H : ℝ) : ℝ := (1 + x ^ 2) * (1 + H ^ 2) / (4 * (x ^ 2 + H ^ 2))

/-- The numerator of `A + B − 2I`, a quadratic form in `(τ, h)`. -/
def numer (x h H τ : ℝ) : ℝ :=
  2 * (1 - x ^ 4) * (3 * H ^ 2 - x ^ 2 - τ ^ 2) * τ ^ 2 -
    4 * (x ^ 2 + H ^ 2) * (1 + x ^ 2 + h ^ 2) * (x ^ 2 + τ ^ 2 - H ^ 2) * τ * h +
    2 * (x ^ 2 + H ^ 2) * ((x ^ 2 + (H + τ) ^ 2) * (x ^ 2 + (H - τ) ^ 2) +
      (2 + h ^ 2) * (x ^ 2 + H ^ 2 + τ ^ 2)) * h ^ 2

/-- `A − B = −(1 + x² + h²) H R / (D₁ D₂)`. -/
def rem (x h H τ : ℝ) : ℝ := (x ^ 2 + H ^ 2 - τ * (τ - h)) * h + (1 - x ^ 2) * τ

/-- `A + B − 2I = N / (4 E D₁ D₂)`. -/
theorem sum_eq {x h H τ : ℝ} (hx : 0 < x) :
    chA x h H τ + chB x h H τ - 2 * chI x H = numer x h H τ /
      (4 * (x ^ 2 + H ^ 2) * (x ^ 2 + (H + τ) ^ 2) * (x ^ 2 + (H - τ) ^ 2)) := by
  have hE : 0 < x ^ 2 + H ^ 2 := by positivity
  have hD1 : 0 < x ^ 2 + (H + τ) ^ 2 := by positivity
  have hD2 : 0 < x ^ 2 + (H - τ) ^ 2 := by positivity
  rw [chA, chB, chI, numer]
  field_simp
  ring

/-- `A − B = −W H R / (D₁ D₂)`. -/
theorem diff_eq {x h H τ : ℝ} (hx : 0 < x) :
    chA x h H τ - chB x h H τ = -((1 + x ^ 2 + h ^ 2) * H * rem x h H τ) /
      ((x ^ 2 + (H + τ) ^ 2) * (x ^ 2 + (H - τ) ^ 2)) := by
  have hD1 : 0 < x ^ 2 + (H + τ) ^ 2 := by positivity
  have hD2 : 0 < x ^ 2 + (H - τ) ^ 2 := by positivity
  rw [chA, chB, rem]
  field_simp
  ring

/-- The cleared numerator `Q` of the second-order condition is nonnegative, given the
two-variable inequalities for a choice of `κ` and `T ≥ τ²`. -/
theorem Q_nonneg {x h H τ κ T : ℝ} (hx1 : 416 / 512 ≤ x) (hx2 : x ≤ 498 / 512) (hh1 : 0 ≤ h)
    (hh2 : h ≤ 16 / 512) (hH1 : 348 / 512 ≤ H) (hH2 : H ≤ 465 / 512) (hτ1 : h ≤ τ)
    (hτT : τ ^ 2 ≤ T) (hT : T ≤ (149 / 1024) ^ 2) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hpsi1 : 0 ≤ psi1 (x ^ 2) (H ^ 2) T κ) (hpsi2 : 0 ≤ psi2 (x ^ 2) (H ^ 2) T κ) :
    0 ≤ (1 + x ^ 2) * (1 + H ^ 2) * ((x ^ 2 + (H + τ) ^ 2) * (x ^ 2 + (H - τ) ^ 2)) *
        numer x h H τ +
      96 / 5 * (x ^ 2 + H ^ 2) ^ 2 * (1 + x ^ 2 + h ^ 2) ^ 2 * H ^ 2 * rem x h H τ ^ 2 := by
  have hx0 : 0 ≤ x := by linarith
  have hτ0 : 0 ≤ τ := le_trans hh1 hτ1
  have hp1 : (416 / 512) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) hx1 2
  have hp2 : x ^ 2 ≤ (498 / 512) ^ 2 := pow_le_pow_left₀ hx0 hx2 2
  have hq1 : (348 / 512) ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ (by norm_num) hH1 2
  have hq2 : H ^ 2 ≤ (465 / 512) ^ 2 := pow_le_pow_left₀ (by linarith) hH2 2
  have hhh : h ^ 2 ≤ (16 / 512) ^ 2 := pow_le_pow_left₀ hh1 hh2 2
  have ht2 : τ ^ 2 ≤ (149 / 1024) ^ 2 := le_trans hτT hT
  have hτh : τ * h ≤ τ ^ 2 := by nlinarith
  obtain ⟨D, hD⟩ : ∃ D, D = (x ^ 2 + (H + τ) ^ 2) * (x ^ 2 + (H - τ) ^ 2) := ⟨_, rfl⟩
  obtain ⟨E', hE'⟩ : ∃ E', E' = x ^ 2 + H ^ 2 - τ * (τ - h) := ⟨_, rfl⟩
  have hDid : D = (x ^ 2 + H ^ 2) ^ 2 + τ ^ 2 * (2 * x ^ 2 - 2 * H ^ 2 + τ ^ 2) := by
    rw [hD]; ring
  have hD1 : D ≤ (x ^ 2 + H ^ 2) ^ 2 * (1 + τ ^ 2) := by
    have hE2 : 2 * x ^ 2 - 2 * H ^ 2 + τ ^ 2 ≤ (x ^ 2 + H ^ 2) ^ 2 := by
      norm_num at hp1 hp2 hq1 hq2 ht2 ⊢
      nlinarith
    have := mul_le_mul_of_nonneg_left hE2 (sq_nonneg τ)
    rw [hDid]
    linarith
  have hD0 : (x ^ 2 + H ^ 2) ^ 2 - τ ^ 2 ≤ D := by
    have hE2 : -1 ≤ 2 * x ^ 2 - 2 * H ^ 2 + τ ^ 2 := by
      norm_num at hp1 hq2 ⊢
      nlinarith [sq_nonneg τ]
    have := mul_le_mul_of_nonneg_left hE2 (sq_nonneg τ)
    rw [hDid]
    linarith
  have hE'1 : x ^ 2 + H ^ 2 - τ ^ 2 ≤ E' := by
    rw [hE']
    linear_combination mul_nonneg hτ0 hh1
  have hconv : 0 ≤ 3 * H ^ 2 - x ^ 2 - τ ^ 2 := by norm_num at hp2 hq1 ht2 ⊢; linarith
  have hET : κ ≤ x ^ 2 + H ^ 2 - T := by norm_num at hp1 hq1 hT ⊢; linarith
  have hph1 := phi1_nonneg (p := x ^ 2) (q := H ^ 2) (t2 := τ ^ 2) (h2 := h ^ 2) (D := D)
    (E' := E') (sq_nonneg x) (le_trans hp2 (by norm_num)) (sq_nonneg H) (sq_nonneg τ) hτT
    (sq_nonneg h) (le_trans hhh (by norm_num)) hκ0 hconv (by rw [hD]; positivity) hD1 hE'1
    (by linarith) hpsi1
  have hph2 := phi2_nonneg (p := x ^ 2) (q := H ^ 2) (t2 := τ ^ 2) (h2 := h ^ 2) (D := D)
    (E' := E') (sq_nonneg x) (le_trans hp2 (by norm_num)) (sq_nonneg H) (sq_nonneg τ) hτT
    (sq_nonneg h) hκ0 (by rw [hD]; positivity) hD0 hD1 hE'1 hET hpsi2
  -- The quadratic form in `(τ, h)`.
  obtain ⟨M, hM⟩ : ∃ M, M = (1 + x ^ 2) * (1 + H ^ 2) * D := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = 96 / 5 * (x ^ 2 + H ^ 2) ^ 2 * (1 + x ^ 2 + h ^ 2) ^ 2 * H ^ 2 :=
    ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * M * (1 + x ^ 2) * (3 * H ^ 2 - x ^ 2 - τ ^ 2) + K * (1 - x ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = -4 * M * (x ^ 2 + H ^ 2) * (1 + x ^ 2 + h ^ 2) *
      (x ^ 2 + τ ^ 2 - H ^ 2) + 2 * K * E' * (1 - x ^ 2) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = 2 * M * (x ^ 2 + H ^ 2) * (D + (2 + h ^ 2) * (x ^ 2 + H ^ 2 + τ ^ 2)) +
      K * E' ^ 2 := ⟨_, rfl⟩
  have hform : (1 + x ^ 2) * (1 + H ^ 2) * ((x ^ 2 + (H + τ) ^ 2) * (x ^ 2 + (H - τ) ^ 2)) *
        numer x h H τ +
      96 / 5 * (x ^ 2 + H ^ 2) ^ 2 * (1 + x ^ 2 + h ^ 2) ^ 2 * H ^ 2 * rem x h H τ ^ 2 =
      (1 - x ^ 2) * a * τ ^ 2 + b * τ * h + g * h ^ 2 := by
    rw [numer, rem, ← hD, ← hE', ha, hb, hg, hM, hK]
    ring
  have he : 0 < 1 - x ^ 2 := by
    have : (498 / 512 : ℝ) ^ 2 < 1 := by norm_num
    linarith
  have ha0 : 0 ≤ a := by
    rw [ha, hM, hK]
    have : 0 ≤ D := by rw [hD]; positivity
    positivity
  have h1 : 0 ≤ b + 2 * κ * a := by
    have : b + 2 * κ * a = 2 * phi1 (x ^ 2) (H ^ 2) (τ ^ 2) (h ^ 2) D E' κ := by
      rw [phi1, hb, ha, hM, hK]
      ring
    rw [this]
    linarith
  have h2 : 0 ≤ (1 - x ^ 2) * g - κ ^ 2 * a := by
    have : (1 - x ^ 2) * g - κ ^ 2 * a = phi2 (x ^ 2) (H ^ 2) (τ ^ 2) (h ^ 2) D E' κ := by
      rw [phi2, hg, ha, hM, hK]
      ring
    rw [this]
    exact hph2
  rw [hform]
  exact quad_nonneg he ha0 h1 h2 hτ0 hh1

/-- The second-order condition `I (A + B − 2I) + (6/5)(A − B)² ≥ 0`. -/
theorem second_order {x h H τ : ℝ} (hx1 : 416 / 512 ≤ x) (hx2 : x ≤ 498 / 512) (hh1 : 0 ≤ h)
    (hh2 : h ≤ 16 / 512) (hH1 : 348 / 512 ≤ H) (hH2 : H ≤ 465 / 512) (hτ1 : h ≤ τ)
    (hτ2 : τ ≤ 149 / 1024) (hτ3 : τ ≤ H - 332 / 512) :
    0 ≤ chI x H * (chA x h H τ + chB x h H τ - 2 * chI x H) +
      6 / 5 * (chA x h H τ - chB x h H τ) ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hτ0 : 0 ≤ τ := le_trans hh1 hτ1
  have hp1 : (416 / 512) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) hx1 2
  have hp2 : x ^ 2 ≤ (498 / 512) ^ 2 := pow_le_pow_left₀ hx0.le hx2 2
  have hq1 : (348 / 512) ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ (by norm_num) hH1 2
  have hq2 : H ^ 2 ≤ (465 / 512) ^ 2 := pow_le_pow_left₀ (by linarith) hH2 2
  have a1 : 0 ≤ x ^ 2 - (416 / 512) ^ 2 := by linarith
  have a2 : 0 ≤ (498 / 512) ^ 2 - x ^ 2 := by linarith
  have hQ : 0 ≤ (1 + x ^ 2) * (1 + H ^ 2) * ((x ^ 2 + (H + τ) ^ 2) * (x ^ 2 + (H - τ) ^ 2)) *
        numer x h H τ +
      96 / 5 * (x ^ 2 + H ^ 2) ^ 2 * (1 + x ^ 2 + h ^ 2) ^ 2 * H ^ 2 * rem x h H τ ^ 2 := by
    rcases le_total H (357 / 512) with hr1 | hr1
    · have hT : τ ^ 2 ≤ (25 / 512) ^ 2 := pow_le_pow_left₀ hτ0 (by linarith) 2
      have b2 : 0 ≤ (357 / 512) ^ 2 - H ^ 2 := by
        have := pow_le_pow_left₀ (by linarith) hr1 2
        linarith
      exact Q_nonneg hx1 hx2 hh1 hh2 hH1 hH2 hτ1 hT (by norm_num) (by norm_num) (by norm_num)
        (psi1_r1 a1 a2 (by linarith)) (psi2_r1 a1 a2 (by linarith) b2)
    rcases le_total H (375 / 512) with hr2 | hr2
    · have hT : τ ^ 2 ≤ (43 / 512) ^ 2 := pow_le_pow_left₀ hτ0 (by linarith) 2
      have b1 : 0 ≤ H ^ 2 - (357 / 512) ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num) hr1 2
        linarith
      have b2 : 0 ≤ (375 / 512) ^ 2 - H ^ 2 := by
        have := pow_le_pow_left₀ (by linarith) hr2 2
        linarith
      exact Q_nonneg hx1 hx2 hh1 hh2 hH1 hH2 hτ1 hT (by norm_num) (by norm_num) (by norm_num)
        (psi1_r2 a1 a2 b1) (psi2_r2 a1 a2 b1 b2)
    · have hT : τ ^ 2 ≤ (149 / 1024) ^ 2 := pow_le_pow_left₀ hτ0 hτ2 2
      have b1 : 0 ≤ H ^ 2 - (375 / 512) ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num) hr2 2
        linarith
      exact Q_nonneg hx1 hx2 hh1 hh2 hH1 hH2 hτ1 hT le_rfl (by norm_num) (by norm_num)
        (psi1_r3 a1 a2 b1) (psi2_r3 a1 a2 b1 (by linarith))
  have hE : 0 < x ^ 2 + H ^ 2 := by positivity
  have hD1 : 0 < x ^ 2 + (H + τ) ^ 2 := by positivity
  have hD2 : 0 < x ^ 2 + (H - τ) ^ 2 := by positivity
  rw [sum_eq hx0, diff_eq hx0, chI]
  obtain ⟨N, hN⟩ : ∃ N, N = numer x h H τ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = rem x h H τ := ⟨_, rfl⟩
  rw [← hN, ← hR] at hQ ⊢
  have key : (1 + x ^ 2) * (1 + H ^ 2) / (4 * (x ^ 2 + H ^ 2)) *
        (N / (4 * (x ^ 2 + H ^ 2) * (x ^ 2 + (H + τ) ^ 2) * (x ^ 2 + (H - τ) ^ 2))) +
      6 / 5 * (-((1 + x ^ 2 + h ^ 2) * H * R) /
        ((x ^ 2 + (H + τ) ^ 2) * (x ^ 2 + (H - τ) ^ 2))) ^ 2 =
      ((1 + x ^ 2) * (1 + H ^ 2) * ((x ^ 2 + (H + τ) ^ 2) * (x ^ 2 + (H - τ) ^ 2)) * N +
        96 / 5 * (x ^ 2 + H ^ 2) ^ 2 * (1 + x ^ 2 + h ^ 2) ^ 2 * H ^ 2 * R ^ 2) /
      (16 * (x ^ 2 + H ^ 2) ^ 2 * ((x ^ 2 + (H + τ) ^ 2) * (x ^ 2 + (H - τ) ^ 2)) ^ 2) := by
    field_simp
    ring
  rw [key]
  positivity

/-! ### The bound for `|A − B|` -/

/-- `|A − B| ≤ (2/11) I`, hence `(A − B)² ≤ I²/30`. -/
theorem diff_bound {x h H τ : ℝ} (hx1 : 416 / 512 ≤ x) (hx2 : x ≤ 498 / 512) (hh1 : 0 ≤ h)
    (hh2 : h ≤ 16 / 512) (hH1 : 348 / 512 ≤ H) (hH2 : H ≤ 465 / 512) (hτ1 : h ≤ τ)
    (hτ2 : τ ≤ 149 / 1024) : (chA x h H τ - chB x h H τ) ^ 2 ≤ chI x H ^ 2 / 30 := by
  have hx0 : 0 < x := by linarith
  have hH0 : 0 < H := by linarith
  have hτ0 : 0 ≤ τ := le_trans hh1 hτ1
  have hp1 : (416 / 512) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) hx1 2
  have hp2 : x ^ 2 ≤ (498 / 512) ^ 2 := pow_le_pow_left₀ hx0.le hx2 2
  have hq1 : (348 / 512) ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ (by norm_num) hH1 2
  have hq2 : H ^ 2 ≤ (465 / 512) ^ 2 := pow_le_pow_left₀ hH0.le hH2 2
  have hhh : h ^ 2 ≤ (16 / 512) ^ 2 := pow_le_pow_left₀ hh1 hh2 2
  have ht2 : τ ^ 2 ≤ (149 / 1024) ^ 2 := pow_le_pow_left₀ hτ0 hτ2 2
  have hτh : τ * h ≤ τ ^ 2 := by nlinarith
  obtain ⟨E, hE⟩ : ∃ E, E = x ^ 2 + H ^ 2 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = 1 + x ^ 2 + h ^ 2 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = (x ^ 2 + (H + τ) ^ 2) * (x ^ 2 + (H - τ) ^ 2) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; positivity
  have hD0 : 0 < D := by rw [hD]; positivity
  have hc : 0 ≤ 1 - x ^ 2 := by
    have : (498 / 512 : ℝ) ^ 2 < 1 := by norm_num
    linarith
  -- `0 ≤ R ≤ E h + (1 − x²) τ`.
  have hR0 : 0 ≤ rem x h H τ := by
    rw [rem]
    have : 0 ≤ x ^ 2 + H ^ 2 - τ * (τ - h) := by norm_num at hp1 hq1 ht2 ⊢; nlinarith
    positivity
  have hR1 : rem x h H τ ≤ E * h + (1 - x ^ 2) * τ := by
    rw [rem, hE]
    have : 0 ≤ τ * (τ - h) * h := by
      have : 0 ≤ τ - h := by linarith
      positivity
    linarith
  -- The four estimates.
  have hW1 : W ≤ (1 + x ^ 2) * (1025 / 1024) := by rw [hW]; norm_num at hhh ⊢; nlinarith
  have hH : 2 * H ≤ 1 + H ^ 2 := by nlinarith [sq_nonneg (H - 1)]
  have hDE : E * (E - τ ^ 2) ≤ D := by
    have : D - E * (E - τ ^ 2) = τ ^ 2 * (3 * x ^ 2 - H ^ 2 + τ ^ 2) := by rw [hD, hE]; ring
    have h3 : 0 ≤ 3 * x ^ 2 - H ^ 2 + τ ^ 2 := by norm_num at hp1 hq2 ⊢; nlinarith [sq_nonneg τ]
    nlinarith [mul_nonneg (sq_nonneg τ) h3]
  have hlin : 11 * (1025 / 1024) * (E * h + (1 - x ^ 2) * τ) ≤ E - τ ^ 2 := by
    have e1 : E * h ≤ E * (16 / 512) := mul_le_mul_of_nonneg_left hh2 hE0.le
    have e2 : (1 - x ^ 2) * τ ≤ (1 - x ^ 2) * (149 / 1024) := mul_le_mul_of_nonneg_left hτ2 hc
    rw [hE] at e1 ⊢
    norm_num at hp1 hq1 ht2 e1 e2 ⊢
    linarith
  -- `22 E W H R ≤ (1 + x²)(1 + H²) D`.
  have hmain : 22 * E * W * H * rem x h H τ ≤ (1 + x ^ 2) * (1 + H ^ 2) * D := by
    have hS0 : 0 ≤ E * h + (1 - x ^ 2) * τ := by positivity
    calc 22 * E * W * H * rem x h H τ
        ≤ 22 * E * ((1 + x ^ 2) * (1025 / 1024)) * H * (E * h + (1 - x ^ 2) * τ) := by
          gcongr
      _ = 11 * (2 * H) * E * (1 + x ^ 2) * ((1025 / 1024) * (E * h + (1 - x ^ 2) * τ)) := by ring
      _ ≤ 11 * (1 + H ^ 2) * E * (1 + x ^ 2) * ((1025 / 1024) * (E * h + (1 - x ^ 2) * τ)) := by
          gcongr
      _ = (1 + H ^ 2) * E * (1 + x ^ 2) * (11 * (1025 / 1024) * (E * h + (1 - x ^ 2) * τ)) := by
          ring
      _ ≤ (1 + H ^ 2) * E * (1 + x ^ 2) * (E - τ ^ 2) := by gcongr
      _ = (1 + x ^ 2) * (1 + H ^ 2) * (E * (E - τ ^ 2)) := by ring
      _ ≤ (1 + x ^ 2) * (1 + H ^ 2) * D := by gcongr
  -- Conclude with `|A − B| ≤ (2/11) I` and `4/121 ≤ 1/30`.
  have hI0 : 0 < chI x H := by rw [chI]; positivity
  have hX0 : 0 ≤ W * H * rem x h H τ / D := by
    have : 0 ≤ W := by rw [hW]; positivity
    positivity
  have hX : W * H * rem x h H τ / D ≤ 2 / 11 * chI x H := by
    rw [chI, ← hE, div_le_iff₀ hD0]
    have : 2 / 11 * ((1 + x ^ 2) * (1 + H ^ 2) / (4 * E)) * D =
        (1 + x ^ 2) * (1 + H ^ 2) * D / (22 * E) := by field_simp; ring
    rw [this, le_div_iff₀ (by positivity)]
    linarith
  have hdiff : chA x h H τ - chB x h H τ = -(W * H * rem x h H τ / D) := by
    rw [diff_eq hx0, ← hW, ← hD, neg_div]
  rw [hdiff, neg_sq]
  have := pow_le_pow_left₀ hX0 hX 2
  have h4 : (2 / 11 * chI x H) ^ 2 ≤ chI x H ^ 2 / 30 := by
    have : 0 ≤ chI x H ^ 2 := sq_nonneg _
    nlinarith
  linarith

/-! ### Powers -/

/-- `A + B ≥ 2I` gives `A^u + B^u ≥ 2I^u` for `u ≥ 1`. -/
theorem rpow_add_ge {u A B I : ℝ} (hu : 1 ≤ u) (hA : 0 ≤ A) (hB : 0 ≤ B) (hI : 0 < I)
    (h : 2 * I ≤ A + B) : 2 * I ^ u ≤ A ^ u + B ^ u := by
  obtain ⟨m, hm⟩ : ∃ m, m = (A + B) / 2 := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; linarith
  have tA := Task_G3_2.rpow_tangent hu hm0 hA
  have tB := Task_G3_2.rpow_tangent hu hm0 hB
  have hzero : u * m ^ (u - 1) * (A - m) + u * m ^ (u - 1) * (B - m) = 0 := by
    rw [hm]
    ring
  have hIm : I ^ u ≤ m ^ u := rpow_le_rpow hI.le (by rw [hm]; linarith) (by linarith)
  linarith

/-- `A⁶ + B⁶ ≥ 2 I⁶` gives `A^{s/2} + B^{s/2} ≥ 2 I^{s/2}` for `s ≥ 12`. -/
theorem pow_transfer {s A B I : ℝ} (hs : 12 ≤ s) (hA : 0 < A) (hB : 0 < B) (hI : 0 < I)
    (h : 2 * I ^ 6 ≤ A ^ 6 + B ^ 6) : 2 * I ^ (s / 2) ≤ A ^ (s / 2) + B ^ (s / 2) := by
  have key : ∀ Z : ℝ, 0 < Z → Z ^ (s / 2) = (Z ^ 6) ^ (s / 12) := by
    intro Z hZ
    rw [← Real.rpow_natCast, ← Real.rpow_mul hZ.le]
    congr 1
    push_cast
    ring
  rw [key A hA, key B hB, key I hI]
  exact rpow_add_ge (by linarith) (by positivity) (by positivity) (by positivity) h

/-! ### The chords of the avatar -/

/-- `1 / chordSq` of two inverse stereographic images. -/
def invChord (a b : Plane) : ℝ := (1 + ‖a‖ ^ 2) * (1 + ‖b‖ ^ 2) / (4 * dist a b ^ 2)

theorem pairEnergy_eq {s : ℝ} (hs : 0 < s) {p : Parameters} {i j : Fin 5} {a b : Plane}
    (ha : avatar p i = inverseStereo a) (hb : avatar p j = inverseStereo b)
    (hab : 0 < dist a b) : pairEnergy s p i j = invChord a b ^ (s / 2) := by
  have hD : 0 < dist a b ^ 2 := pow_pos hab 2
  rw [pairEnergy, ha, hb, chordSq_inverseStereo, Task_G3_2.riesz_eq hs (by positivity), inv_div]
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

/-- The comparison for one group, in the coordinates of `horizontalBox`. -/
theorem group {s x h l u : ℝ} (hs : 12 ≤ s) (hx1 : 416 / 512 ≤ x) (hx2 : x ≤ 498 / 512)
    (hh1 : 0 ≤ h) (hh2 : h ≤ 16 / 512) (hl1 : -465 / 512 ≤ l) (hl2 : l ≤ -348 / 512)
    (hu1 : 348 / 512 ≤ u) (hu2 : u ≤ 465 / 512) (hσ : l + u ≤ 0) :
    2 * chI x ((u - l) / 2) ^ (s / 2) ≤
      chA x h ((u - l) / 2) (h - (l + u) / 2) ^ (s / 2) +
        chB x h ((u - l) / 2) (h - (l + u) / 2) ^ (s / 2) := by
  have hx0 : 0 < x := by linarith
  have hH1 : 348 / 512 ≤ (u - l) / 2 := by linarith
  have hH2 : (u - l) / 2 ≤ 465 / 512 := by linarith
  have hτ1 : h ≤ h - (l + u) / 2 := by linarith
  have hτ2 : h - (l + u) / 2 ≤ 149 / 1024 := by linarith
  have hτ3 : h - (l + u) / 2 ≤ (u - l) / 2 - 332 / 512 := by linarith
  have hA : 0 < chA x h ((u - l) / 2) (h - (l + u) / 2) := by rw [chA]; positivity
  have hB : 0 < chB x h ((u - l) / 2) (h - (l + u) / 2) := by rw [chB]; positivity
  have hI : 0 < chI x ((u - l) / 2) := by rw [chI]; positivity
  apply pow_transfer hs hA hB hI
  exact sixth hI (second_order hx1 hx2 hh1 hh2 hH1 hH2 hτ1 hτ2 hτ3)
    (diff_bound hx1 hx2 hh1 hh2 hH1 hH2 hτ1 hτ2)

/-! ### The delivery -/

/-- G3-6: B43 on the nonpositive-offset half, for every `s ≥ 12`. -/
theorem proof : FivePointEnergy.TaskStatements.G3.G3_6 := by
  intro p hp hh hσ s hs
  obtain ⟨x, h, l, u, hx, hh', hl, hu, rfl⟩ := hp
  simp only [Set.mem_Icc] at hx hh' hl hu
  simp only [Matrix.cons_val, plane_one] at hh hσ
  have hs0 : 0 < s := by linarith
  have hx0 : 0 < x := by linarith [hx.1]
  have hxne : x ≠ 0 := hx0.ne'
  have hnx : -x ≠ 0 := neg_ne_zero.2 hxne
  have hvert : verticalStep ![plane x h, plane 0 l, plane (-x) h, plane 0 u] =
      axisParameters x ((u - l) / 2) := by
    simp [verticalStep]
  rw [hvert]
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
  have key := group (s := s) (x := x) (h := h) (l := l) (u := u) hs (by linarith [hx.1])
    (by linarith [hx.2]) hh (by linarith [hh'.2]) (by linarith [hl.1]) (by linarith [hl.2])
    (by linarith [hu.1]) (by linarith [hu.2]) hσ
  have vA : ∀ c : ℝ, c = x ∨ c = -x →
      invChord (plane c h) (plane 0 l) = chA x h ((u - l) / 2) (h - (l + u) / 2) := by
    rintro c (rfl | rfl) <;> rw [invChord_plane, chA] <;> ring
  have vB : ∀ c : ℝ, c = x ∨ c = -x →
      invChord (plane c h) (plane 0 u) = chB x h ((u - l) / 2) (h - (l + u) / 2) := by
    rintro c (rfl | rfl) <;> rw [invChord_plane, chB] <;> ring
  have vI : ∀ c : ℝ, c = x ∨ c = -x → ∀ e : ℝ, e = (u - l) / 2 ∨ e = -((u - l) / 2) →
      invChord (plane c 0) (plane 0 e) = chI x ((u - l) / 2) := by
    rintro c (rfl | rfl) e (rfl | rfl) <;> rw [invChord_plane, chI] <;> ring
  simp only [crossEnergy]
  rw [pairEnergy_eq hs0 hp0 hp1 (dist_plane_pos hxne),
    pairEnergy_eq hs0 hp0 hp3 (dist_plane_pos hxne),
    pairEnergy_eq hs0 hp2 hp1 (dist_plane_pos hnx), pairEnergy_eq hs0 hp2 hp3 (dist_plane_pos hnx),
    pairEnergy_eq hs0 hq0 hq1 (dist_plane_pos hxne),
    pairEnergy_eq hs0 hq0 hq3 (dist_plane_pos hxne),
    pairEnergy_eq hs0 hq2 hq1 (dist_plane_pos hnx), pairEnergy_eq hs0 hq2 hq3 (dist_plane_pos hnx),
    vA x (Or.inl rfl), vB x (Or.inl rfl), vA (-x) (Or.inr rfl), vB (-x) (Or.inr rfl),
    vI x (Or.inl rfl) _ (Or.inr rfl), vI x (Or.inl rfl) _ (Or.inl rfl),
    vI (-x) (Or.inr rfl) _ (Or.inr rfl), vI (-x) (Or.inr rfl) _ (Or.inl rfl)]
  constructor <;> linarith

end FivePointEnergy.Tasks.G3.Task_G3_6
