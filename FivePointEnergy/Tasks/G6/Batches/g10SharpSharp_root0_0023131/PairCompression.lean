module

public import FivePointEnergy.Tasks.G6.Batches.g10SharpSharp_root0_0023131.Horizontal
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The energy throughout the competition region is bounded below by the two sums of opposite-pair heights. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Batches.g10SharpSharp_root0_0023131

/-- The four non-polar unit sphere points are `(a₀, 0, z₀)`, `(-b₁, -c₁, z₁)`,
`(-a₂, c₂, z₂)`, and `(-b₃, c₃, z₃)`. -/
structure Points where
  a₀ : ℝ
  b₁ : ℝ
  a₂ : ℝ
  b₃ : ℝ
  c₁ : ℝ
  c₂ : ℝ
  c₃ : ℝ
  z₀ : ℝ
  z₁ : ℝ
  z₂ : ℝ
  z₃ : ℝ

structure Bounds (x : Points) : Prop where
  ha₀ : 19 / 20 ≤ x.a₀
  ha₂ : 19 / 20 ≤ x.a₂
  hb₁ : -(1 / 16) ≤ x.b₁ ∧ x.b₁ ≤ 1 / 16
  hb₃ : -(1 / 16) ≤ x.b₃ ∧ x.b₃ ≤ 1 / 16
  hc₁ : 9 / 10 ≤ x.c₁
  hc₂ : 0 ≤ x.c₂ ∧ x.c₂ ≤ 1 / 16
  hc₃ : 9 / 10 ≤ x.c₃
  hz₀ : -(1 / 6) ≤ x.z₀ ∧ x.z₀ ≤ 0
  hz₁ : -(3 / 8) ≤ x.z₁ ∧ x.z₁ ≤ 0
  hz₂ : -(1 / 4) ≤ x.z₂ ∧ x.z₂ ≤ x.z₀
  hz₃ : -(3 / 8) ≤ x.z₃ ∧ x.z₃ ≤ 0
  unit₀ : x.a₀ ^ 2 + x.z₀ ^ 2 = 1
  unit₁ : x.b₁ ^ 2 + x.c₁ ^ 2 + x.z₁ ^ 2 = 1
  unit₂ : x.a₂ ^ 2 + x.c₂ ^ 2 + x.z₂ ^ 2 = 1
  unit₃ : x.b₃ ^ 2 + x.c₃ ^ 2 + x.z₃ ^ 2 = 1

def Points.dot01 (x : Points) := -x.a₀ * x.b₁ + x.z₀ * x.z₁

def Points.dot03 (x : Points) := -x.a₀ * x.b₃ + x.z₀ * x.z₃

def Points.dot21 (x : Points) := x.a₂ * x.b₁ - x.c₂ * x.c₁ + x.z₂ * x.z₁

def Points.dot23 (x : Points) := x.a₂ * x.b₃ + x.c₂ * x.c₃ + x.z₂ * x.z₃

def Points.partialEnergy (x : Points) :=
  pairPolynomial (2 + 2 * x.dot01) + pairPolynomial (2 + 2 * x.dot03) +
  pairPolynomial (2 + 2 * x.dot21) + pairPolynomial (2 + 2 * x.dot23) +
  pairPolynomial (2 + 2 * x.z₀) + pairPolynomial (2 + 2 * x.z₂) +
  pairPolynomial (2 + 2 * x.z₁) + pairPolynomial (2 + 2 * x.z₃)

theorem partialEnergy_gt_14363 (x : Points) (h : Bounds x) : 14363 < x.partialEnergy := by
  let p := -(x.z₀ + x.z₂)
  let q := -(x.z₁ + x.z₃)
  let d := x.z₀ - x.z₂
  let e := x.z₃ - x.z₁
  let a := x.a₀ + x.a₂
  let c := x.c₁ + x.c₃
  let u := x.a₀ - x.a₂
  let w := x.c₃ - x.c₁
  let s := x.b₁ - x.b₃
  let r := x.b₁ + x.b₃
  let v := x.c₂
  let I := a * r + v * w + d * q
  let J := u * s + v * c - p * e
  let μ := 2 + p * q / 2
  have hz₂ : x.z₂ ≤ 0 := h.hz₂.2.trans h.hz₀.2
  have hp₀ : 0 ≤ p := by dsimp [p]; linarith only [h.hz₀.2, hz₂]
  have hp₁ : p ≤ 5 / 12 := by dsimp [p]; linarith only [h.hz₀.1, h.hz₂.1]
  have hq₀ : 0 ≤ q := by dsimp [q]; linarith only [h.hz₁.2, h.hz₃.2]
  have hq₁ : q ≤ 3 / 4 := by dsimp [q]; linarith only [h.hz₁.1, h.hz₃.1]
  have hd₀ : 0 ≤ d := by dsimp [d]; linarith only [h.hz₂.2]
  have hd₁ : d ≤ 1 / 4 := by dsimp [d]; linarith only [h.hz₀.2, h.hz₂.1]
  have he₀ : -(3 / 8) ≤ e := by dsimp [e]; linarith only [h.hz₁.2, h.hz₃.1]
  have ha : 19 / 10 ≤ a := by dsimp [a]; linarith only [h.ha₀, h.ha₂]
  have hc : 9 / 5 ≤ c := by dsimp [c]; linarith only [h.hc₁, h.hc₃]
  have hr : |r| ≤ 1 / 8 := by
    rw [abs_le]
    dsimp [r]
    constructor <;> linarith only [h.hb₁.1, h.hb₁.2, h.hb₃.1, h.hb₃.2]
  have hs : |s| ≤ 1 / 8 := by
    rw [abs_le]
    dsimp [s]
    constructor <;> linarith only [h.hb₁.1, h.hb₁.2, h.hb₃.1, h.hb₃.2]
  have hu : u * a = p * d + v ^ 2 := by
    dsimp [u, a, p, d, v]
    nlinarith only [h.unit₀, h.unit₂]
  have hw : w * c = q * e + r * s := by
    dsimp [w, c, q, e, r, s]
    nlinarith only [h.unit₁, h.unit₃]
  have hμ : 2 ≤ μ := by
    dsimp [μ]
    linarith only [mul_nonneg hp₀ hq₀]
  have hμ' : μ ≤ 69 / 32 := by
    dsimp [μ]
    linarith only [mul_le_mul hp₁ hq₁ hq₀ (show 0 ≤ (5 / 12 : ℝ) by norm_num)]
  have hμ₀ : 0 ≤ μ := by linarith only [hμ]
  have hα₀ : 0 ≤ 2 * pairSlope μ := by
    unfold pairSlope
    positivity
  have hα₁ : 2 * pairSlope μ ≤ 28000 := calc
    _ ≤ 2 * pairSlope (69 / 32 : ℝ) := by unfold pairSlope; gcongr
    _ ≤ _ := by norm_num [pairSlope]
  have hax : x.a₀ ≤ 1 := by nlinarith only [h.unit₀, sq_nonneg x.z₀, sq_nonneg (x.a₀-1)]
  have hax₂ : x.a₂ ≤ 1 := by
    nlinarith only [h.unit₂, sq_nonneg x.c₂, sq_nonneg x.z₂, sq_nonneg (x.a₂-1)]
  have hcy : x.c₁ ≤ 1 := by
    nlinarith only [h.unit₁, sq_nonneg x.b₁, sq_nonneg x.z₁, sq_nonneg (x.c₁-1)]
  have hcy₃ : x.c₃ ≤ 1 := by
    nlinarith only [h.unit₃, sq_nonneg x.b₃, sq_nonneg x.z₃, sq_nonneg (x.c₃-1)]
  have hwsmall : |w| ≤ 1 / 10 := by
    rw [abs_le]
    dsimp [w]
    constructor <;> linarith only [hcy,hcy₃,h.hc₁,h.hc₃]
  have budget := horizontal_budget ha hc h.hc₂.1 (show v ≤ 1 / 8 by dsimp [v]; linarith only [h.hc₂.2])
    hr hs hwsmall hp₀ hp₁ hq₀ hq₁ hd₀ hd₁ he₀ hα₀ hα₁ hu hw (show I = _ from rfl) (show J = _ from rfl)
  have hproduct {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
      (hb : -(1 / 16) ≤ b ∧ b ≤ 1 / 16) : -(1 / 16) ≤ a*b ∧ a*b ≤ 1 / 16 := by
    have hlo := mul_le_mul_of_nonneg_left hb.1 ha
    have hhi := mul_le_mul_of_nonneg_left hb.2 ha
    constructor <;> linarith only [ha', hlo, hhi]
  let u₁ := 2 + 2 * x.dot01
  let u₂ := 2 + 2 * x.dot03
  let u₃ := 2 + 2 * x.dot21
  let u₄ := 2 + 2 * x.dot23
  have hu₁ : 7 / 4 ≤ u₁ := by
    dsimp [u₁, Points.dot01]
    nlinarith only [(hproduct (by linarith only [h.ha₀]) hax h.hb₁).2,
      mul_nonneg_of_nonpos_of_nonpos h.hz₀.2 h.hz₁.2]
  have hu₂ : 7 / 4 ≤ u₂ := by
    dsimp [u₂, Points.dot03]
    nlinarith only [(hproduct (by linarith only [h.ha₀]) hax h.hb₃).2,
      mul_nonneg_of_nonpos_of_nonpos h.hz₀.2 h.hz₃.2]
  have hu₃ : 7 / 4 ≤ u₃ := by
    dsimp [u₃, Points.dot21]
    nlinarith only [mul_le_mul hcy h.hc₂.2 h.hc₂.1 (by norm_num),
      (hproduct (by linarith only [h.ha₂]) hax₂ h.hb₁).1,
      mul_nonneg_of_nonpos_of_nonpos hz₂ h.hz₁.2]
  have hu₄ : 7 / 4 ≤ u₄ := by
    dsimp [u₄, Points.dot23]
    nlinarith only [(hproduct (by linarith only [h.ha₂]) hax₂ h.hb₃).1,
      mul_nonneg h.hc₂.1 (show 0 ≤ x.c₃ by linarith only [h.hc₃]),
      mul_nonneg_of_nonpos_of_nonpos hz₂ h.hz₃.2]
  have hlin : pairSlope μ * (u₁ - μ) + pairSlope μ * (u₂ - μ) +
      pairSlope μ * (u₃ - μ) + pairSlope μ * (u₄ - μ) = -(2 * pairSlope μ) * (u * r - v * w) := by
    dsimp only [u₁, u₂, u₃, u₄, Points.dot01, Points.dot03, Points.dot21, Points.dot23,
      μ, p, q, u, r, v, w]
    ring
  have hsquare : (u₁ - μ) ^ 2 + (u₂ - μ) ^ 2 + (u₃ - μ) ^ 2 + (u₄ - μ) ^ 2 =
      (u * r - v * w) ^ 2 + I ^ 2 + J ^ 2 + (x.dot03 - x.dot01 - x.dot23 + x.dot21) ^ 2 := by
    dsimp only [u₁, u₂, u₃, u₄, μ, p, q, u, r, v, w, I, J, a, c, d, e, s,
      Points.dot01, Points.dot03, Points.dot21, Points.dot23]
    ring
  have hadj : 4 * pairPolynomial μ - (2 * pairSlope μ) * (u * r - v * w) + 10000 * (I ^ 2 + J ^ 2) ≤
      pairPolynomial u₁ + pairPolynomial u₂ + pairPolynomial u₃ + pairPolynomial u₄ := by
    linarith only [adjacent_tangent hμ hu₁, adjacent_tangent hμ hu₂, adjacent_tangent hμ hu₃,
      adjacent_tangent hμ hu₄, hlin, hsquare, sq_nonneg (u * r - v * w),
      sq_nonneg (x.dot03 - x.dot01 - x.dot23 + x.dot21)]
  have hpn : 3 / 2 ≤ 2 - p := by linarith only [hp₁]
  have hqn : 5 / 4 ≤ 2 - q := by linarith only [hq₁]
  have hnx : 2 * pairPolynomial (2 - p) + 4000 * d ^ 2 ≤
      pairPolynomial (2 + 2 * x.z₀) + pairPolynomial (2 + 2 * x.z₂) := by
    have h₀ := north_x_tangent hpn (u := 2 + 2 * x.z₀) (by linarith only [h.hz₀.1])
    have h₂ := north_x_tangent hpn (u := 2 + 2 * x.z₂) (by linarith only [h.hz₂.1])
    have h₀' : 2 + 2 * x.z₀ - (2 - p) = d := by dsimp [p, d]; ring
    have h₂' : 2 + 2 * x.z₂ - (2 - p) = -d := by dsimp [p, d]; ring
    rw [h₀'] at h₀
    rw [h₂'] at h₂
    linarith only [h₀, h₂]
  have hny : 2 * pairPolynomial (2 - q) + 1800 * e ^ 2 ≤
      pairPolynomial (2 + 2 * x.z₁) + pairPolynomial (2 + 2 * x.z₃) := by
    have h₁ := north_y_tangent hqn (u := 2 + 2 * x.z₁) (by linarith only [h.hz₁.1])
    have h₃ := north_y_tangent hqn (u := 2 + 2 * x.z₃) (by linarith only [h.hz₃.1])
    have h₁' : 2 + 2 * x.z₁ - (2 - q) = -e := by dsimp [q, e]; ring
    have h₃' : 2 + 2 * x.z₃ - (2 - q) = e := by dsimp [q, e]; ring
    rw [h₁'] at h₁
    rw [h₃'] at h₃
    linarith only [h₁, h₃]
  have lower : heightModel p q ≤ x.partialEnergy := by
    change 4 * pairPolynomial μ + 2 * pairPolynomial (2 - p) + 2 * pairPolynomial (2 - q) ≤
      pairPolynomial u₁ + pairPolynomial u₂ + pairPolynomial u₃ + pairPolynomial u₄ +
        pairPolynomial (2 + 2 * x.z₀) + pairPolynomial (2 + 2 * x.z₂) +
        pairPolynomial (2 + 2 * x.z₁) + pairPolynomial (2 + 2 * x.z₃)
    linarith only [hadj, hnx, hny, budget]
  exact (heightModel_gt_14363 hp₀ hp₁ hq₀ hq₁).trans_le lower

theorem partialEnergy_gt (x : Points) (h : Bounds x) : 14361 < x.partialEnergy :=
  lt_trans (by norm_num : (14361 : ℝ) < 14363) (partialEnergy_gt_14363 x h)

end FivePointEnergy.Tasks.G6.Batches.g10SharpSharp_root0_0023131
