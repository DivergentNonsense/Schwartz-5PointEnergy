module

public import FivePointEnergy.TaskStatements.G3
public import FivePointEnergy.Tasks.G3.Task_G3_2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # G3-3: B32, the horizontal step (Schwartz v4, Lemmas 6.8–6.9)

Delivery for `FivePointEnergy.Tasks.G3.Task_G3_3.proof`, target path
`FivePointEnergy/Tasks/G3/Task_G3_3.lean`. The proof is analytic and does not use the registered
positivity certificates.

The points `0 = (X₀, k)` and `2 = (X₂, k)` share the height `k`, and `3 = (a, b)`. The horizontal
step sends them to `(±x, k)` and `(0, b)` with `x = (X₀ − X₂)/2`. Write `m = (X₀ + X₂)/2`,
`e = m − a` and `K = b − k`.

* `core3`: at `s = 2` the inverse squared chords `A₀, A₂` from `3` to `0, 2` satisfy
  `A₀ + A₂ ≥ 2I`, where `I` is the common value of the two image chords. The difference is
  `N / (4 E D₊ D₋)` with `E = x² + K²` and `D± = (x ± e)² + K²`, and `N = α e² + β a² + γ e a`
  is a quadratic form in `(e, a)` (`numer3`). Its discriminant is nonpositive by
  `(e² + K² − x²)² ≤ (3/5) c₀` with `c₀ = 1 + k² − K²` (`bound_i`) and by a lower bound for the
  remaining factor of `αβ` (`bound_ii`).
* The two image chords are equal, and the tangent lines of `t ↦ t^u` carry `A₀ + A₂ ≥ 2I` to
  every `s ≥ 2` (`rpow_add_ge`).
* The point `1` lies in the lower half-plane. With `(a, −b)` and height `−k` its two chords are
  those of the first case.
-/

@[expose] public section

noncomputable section

namespace FivePointEnergy.Tasks.G3.Task_G3_3

open FivePointEnergy.TaskStatements.G3 FivePointEnergy.Contracts Real

/-! ### The inequality at `s = 2` -/

/-- Bound (i): `(e² + K² − x²)² ≤ (3/5)(1 + k² − K²)` on the B32 box. -/
theorem bound_i {x e K k : ℝ} (hx1 : 416 / 512 ≤ x) (hx2 : x ≤ 498 / 512)
    (he1 : -81 / 512 ≤ e) (he2 : e ≤ 81 / 512) (hK1 : 332 / 512 ≤ K) (hK2 : K ≤ 481 / 512) :
    (e ^ 2 + K ^ 2 - x ^ 2) ^ 2 ≤ 3 / 5 * (1 + k ^ 2 - K ^ 2) := by
  have hc : 1 - K ^ 2 ≤ 1 + k ^ 2 - K ^ 2 := by linarith [sq_nonneg k]
  have hxsq1 : (416 / 512) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) hx1 2
  have hxsq2 : x ^ 2 ≤ (498 / 512) ^ 2 := pow_le_pow_left₀ (by linarith) hx2 2
  have hesq : e ^ 2 ≤ (81 / 512) ^ 2 := sq_le_sq' (by linarith) he2
  have hKsq1 : (332 / 512) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (by norm_num) hK1 2
  have hKsq2 : K ^ 2 ≤ (481 / 512) ^ 2 := pow_le_pow_left₀ (by linarith) hK2 2
  obtain ⟨u, hu⟩ : ∃ u, u = K ^ 2 := ⟨_, rfl⟩
  rw [← hu] at hc hKsq1 hKsq2 ⊢
  norm_num at hxsq1 hxsq2 hesq hKsq1 hKsq2
  rcases le_or_gt 0 (e ^ 2 + u - x ^ 2) with hq | hq
  · have h1 : e ^ 2 + u - x ^ 2 ≤ u - 166495 / 262144 := by linarith
    have hu0 : 166495 / 262144 ≤ u := by linarith
    have h2 : (e ^ 2 + u - x ^ 2) ^ 2 ≤ (u - 166495 / 262144) ^ 2 := pow_le_pow_left₀ hq h1 2
    have h3 : (u - 166495 / 262144) ^ 2 ≤ 3 / 5 * (1 - u) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hu0) (sub_nonneg.2 hKsq2)]
    linarith
  · have hu1 : u ≤ 248004 / 262144 := by nlinarith [sq_nonneg e]
    have h1 : -(e ^ 2 + u - x ^ 2) ≤ 248004 / 262144 - u := by nlinarith [sq_nonneg e]
    have h2 : (e ^ 2 + u - x ^ 2) ^ 2 ≤ (248004 / 262144 - u) ^ 2 := by
      rw [← neg_sq]
      exact pow_le_pow_left₀ (by linarith) h1 2
    have h3 : (248004 / 262144 - u) ^ 2 ≤ 3 / 5 * (1 - u) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hKsq1) (sub_nonneg.2 hu1)]
    linarith

/-- Bound (ii): the factor of `αβ` beyond `c₀` dominates `(3/5) E (1 + a² + b²)²`. -/
theorem bound_ii {x e K k a b : ℝ} (hx1 : 416 / 512 ≤ x) (hx2 : x ≤ 498 / 512)
    (he1 : -81 / 512 ≤ e) (he2 : e ≤ 81 / 512) (hK1 : 332 / 512 ≤ K) (hK2 : K ≤ 481 / 512)
    (ha1 : -32 / 512 ≤ a) (ha2 : a ≤ 32 / 512) (hb1 : 348 / 512 ≤ b) (hb2 : b ≤ 465 / 512) :
    3 / 5 * (x ^ 2 + K ^ 2) * (1 + a ^ 2 + b ^ 2) ^ 2 ≤
      (1 + b ^ 2) * (3 * x ^ 2 - K ^ 2 - e ^ 2) *
        (((x + e) ^ 2 + K ^ 2) * ((x - e) ^ 2 + K ^ 2) +
          ((1 + k ^ 2 - K ^ 2) + (1 + a ^ 2 + b ^ 2)) * (x ^ 2 + K ^ 2 + e ^ 2)) := by
  have hx0 : 0 ≤ x := by linarith
  have hxsq1 : (416 / 512) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) hx1 2
  have hesq : e ^ 2 ≤ (81 / 512) ^ 2 := sq_le_sq' (by linarith) he2
  have hKsq1 : (332 / 512) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (by norm_num) hK1 2
  have hKsq2 : K ^ 2 ≤ (481 / 512) ^ 2 := pow_le_pow_left₀ (by linarith) hK2 2
  have hasq : a ^ 2 ≤ (32 / 512) ^ 2 := sq_le_sq' (by linarith) ha2
  have hbsq1 : (348 / 512) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by norm_num) hb1 2
  have hbsq2 : b ^ 2 ≤ (465 / 512) ^ 2 := pow_le_pow_left₀ (by linarith) hb2 2
  obtain ⟨E, hE⟩ : ∃ E, E = x ^ 2 + K ^ 2 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = 1 + a ^ 2 + b ^ 2 := ⟨_, rfl⟩
  obtain ⟨W', hW'⟩ : ∃ W', W' = 1 + b ^ 2 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = 3 * x ^ 2 - K ^ 2 - e ^ 2 := ⟨_, rfl⟩
  obtain ⟨Dp, hDp⟩ : ∃ D, D = (x + e) ^ 2 + K ^ 2 := ⟨_, rfl⟩
  obtain ⟨Dm, hDm⟩ : ∃ D, D = (x - e) ^ 2 + K ^ 2 := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ c, c = 1 + k ^ 2 - K ^ 2 := ⟨_, rfl⟩
  have hgoal : (1 + b ^ 2) * (3 * x ^ 2 - K ^ 2 - e ^ 2) *
      (((x + e) ^ 2 + K ^ 2) * ((x - e) ^ 2 + K ^ 2) +
        ((1 + k ^ 2 - K ^ 2) + (1 + a ^ 2 + b ^ 2)) * (x ^ 2 + K ^ 2 + e ^ 2)) =
      W' * C * (Dp * Dm + (c0 + W) * (E + e ^ 2)) := by
    rw [hW', hC, hDp, hDm, hc0, hW, hE]
  rw [hgoal, show 3 / 5 * (x ^ 2 + K ^ 2) * (1 + a ^ 2 + b ^ 2) ^ 2 = 3 / 5 * E * W ^ 2 by
    rw [hE, hW]]
  norm_num at hxsq1 hesq hKsq1 hKsq2 hasq hbsq1 hbsq2
  have hW'1 : 7 / 5 ≤ W' := by rw [hW']; linarith
  have hW1 : 0 ≤ W := by rw [hW]; positivity
  have hW2 : W ≤ 37 / 20 := by rw [hW]; linarith
  have hC1 : 1 ≤ C := by rw [hC]; linarith
  have hE1 : 1 ≤ E := by rw [hE]; linarith
  have h2xe : 2 * x * (81 / 512) ≤ 8 / 25 := by
    have := mul_le_mul_of_nonneg_right hx2 (by norm_num : (0 : ℝ) ≤ 2 * (81 / 512))
    linarith
  have hxe1 : x * (-(81 / 512)) ≤ x * e := mul_le_mul_of_nonneg_left (by linarith) hx0
  have hxe2 : x * e ≤ x * (81 / 512) := mul_le_mul_of_nonneg_left he2 hx0
  have hDp1 : E - 8 / 25 ≤ Dp := by
    have : Dp = E + 2 * (x * e) + e ^ 2 := by rw [hDp, hE]; ring
    linarith [sq_nonneg e]
  have hDm1 : E - 8 / 25 ≤ Dm := by
    have : Dm = E - 2 * (x * e) + e ^ 2 := by rw [hDm, hE]; ring
    linarith [sq_nonneg e]
  have hcW : 3 / 2 ≤ c0 + W := by
    rw [hc0, hW]
    linarith [sq_nonneg k, sq_nonneg a]
  have hbr : (E - 8 / 25) ^ 2 + 3 / 2 * E ≤ Dp * Dm + (c0 + W) * (E + e ^ 2) := by
    have h1 : (E - 8 / 25) * (E - 8 / 25) ≤ Dp * Dm :=
      mul_le_mul hDp1 hDm1 (by linarith) (by linarith)
    have h2 : 3 / 2 * E ≤ (c0 + W) * (E + e ^ 2) :=
      mul_le_mul hcW (by linarith [sq_nonneg e]) (by linarith) (by linarith)
    have h3 : (E - 8 / 25) ^ 2 = (E - 8 / 25) * (E - 8 / 25) := sq _
    linarith
  have hWC : 0 ≤ W' * C := mul_nonneg (by linarith) (by linarith)
  have hprod : 7 / 5 * 1 * ((E - 8 / 25) ^ 2 + 3 / 2 * E) ≤
      W' * C * (Dp * Dm + (c0 + W) * (E + e ^ 2)) :=
    mul_le_mul (mul_le_mul hW'1 hC1 (by norm_num) (by linarith)) hbr (by positivity) hWC
  have hWsq : W ^ 2 ≤ (37 / 20) ^ 2 := pow_le_pow_left₀ hW1 hW2 2
  have hstep : 3 / 5 * E * W ^ 2 ≤ 3 / 5 * E * (37 / 20) ^ 2 :=
    mul_le_mul_of_nonneg_left hWsq (by linarith)
  linarith [sq_nonneg (E - 8 / 25)]

/-- The numerator `N = α e² + β a² + γ e a` at `s = 2`. -/
def numer3 (x e a b K k : ℝ) : ℝ :=
  2 * (1 + b ^ 2) * (1 + k ^ 2 - K ^ 2) * (3 * x ^ 2 - K ^ 2 - e ^ 2) * e ^ 2 +
    2 * (x ^ 2 + K ^ 2) * (((x + e) ^ 2 + K ^ 2) * ((x - e) ^ 2 + K ^ 2) +
      ((1 + k ^ 2 - K ^ 2) + (1 + a ^ 2 + b ^ 2)) * (x ^ 2 + K ^ 2 + e ^ 2)) * a ^ 2 +
    4 * (x ^ 2 + K ^ 2) * (1 + a ^ 2 + b ^ 2) * (e ^ 2 + K ^ 2 - x ^ 2) * e * a

/-- The quadratic form `N` is nonnegative: its discriminant is nonpositive. -/
theorem numer3_nonneg {x e a b K k : ℝ} (hx1 : 416 / 512 ≤ x) (hx2 : x ≤ 498 / 512)
    (he1 : -81 / 512 ≤ e) (he2 : e ≤ 81 / 512) (hK1 : 332 / 512 ≤ K) (hK2 : K ≤ 481 / 512)
    (ha1 : -32 / 512 ≤ a) (ha2 : a ≤ 32 / 512) (hb1 : 348 / 512 ≤ b) (hb2 : b ≤ 465 / 512) :
    0 ≤ numer3 x e a b K k := by
  obtain ⟨br, hbr⟩ : ∃ br, br = ((x + e) ^ 2 + K ^ 2) * ((x - e) ^ 2 + K ^ 2) +
      ((1 + k ^ 2 - K ^ 2) + (1 + a ^ 2 + b ^ 2)) * (x ^ 2 + K ^ 2 + e ^ 2) := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α, α = 2 * (1 + b ^ 2) * (1 + k ^ 2 - K ^ 2) * (3 * x ^ 2 - K ^ 2 - e ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = 2 * (x ^ 2 + K ^ 2) * br := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = 4 * (x ^ 2 + K ^ 2) * (1 + a ^ 2 + b ^ 2) * (e ^ 2 + K ^ 2 - x ^ 2) :=
    ⟨_, rfl⟩
  have hN : numer3 x e a b K k = α * e ^ 2 + β * a ^ 2 + γ * e * a := by
    rw [numer3, hα, hβ, hγ, hbr]
  rw [hN]
  have hi := bound_i (k := k) hx1 hx2 he1 he2 hK1 hK2
  have hii := bound_ii (k := k) hx1 hx2 he1 he2 hK1 hK2 ha1 ha2 hb1 hb2
  rw [← hbr] at hii
  have hxsq1 : (416 / 512) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) hx1 2
  have hesq : e ^ 2 ≤ (81 / 512) ^ 2 := sq_le_sq' (by linarith) he2
  have hKsq2 : K ^ 2 ≤ (481 / 512) ^ 2 := pow_le_pow_left₀ (by linarith) hK2 2
  norm_num at hxsq1 hesq hKsq2
  have hc0 : 0 < 1 + k ^ 2 - K ^ 2 := by linarith [sq_nonneg k]
  have hC : 0 < 3 * x ^ 2 - K ^ 2 - e ^ 2 := by linarith
  have hE : 0 < x ^ 2 + K ^ 2 := by positivity
  have hα0 : 0 < α := by rw [hα]; positivity
  have key : (x ^ 2 + K ^ 2) * (1 + a ^ 2 + b ^ 2) ^ 2 * (e ^ 2 + K ^ 2 - x ^ 2) ^ 2 ≤
      (1 + k ^ 2 - K ^ 2) * ((1 + b ^ 2) * (3 * x ^ 2 - K ^ 2 - e ^ 2) * br) := by
    calc (x ^ 2 + K ^ 2) * (1 + a ^ 2 + b ^ 2) ^ 2 * (e ^ 2 + K ^ 2 - x ^ 2) ^ 2
        ≤ (x ^ 2 + K ^ 2) * (1 + a ^ 2 + b ^ 2) ^ 2 * (3 / 5 * (1 + k ^ 2 - K ^ 2)) :=
          mul_le_mul_of_nonneg_left hi (by positivity)
      _ = (1 + k ^ 2 - K ^ 2) * (3 / 5 * (x ^ 2 + K ^ 2) * (1 + a ^ 2 + b ^ 2) ^ 2) := by ring
      _ ≤ (1 + k ^ 2 - K ^ 2) * ((1 + b ^ 2) * (3 * x ^ 2 - K ^ 2 - e ^ 2) * br) :=
          mul_le_mul_of_nonneg_left hii hc0.le
  have hdisc : γ ^ 2 ≤ 4 * α * β := by
    have h16 := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 16 * (x ^ 2 + K ^ 2))
    rw [hα, hβ, hγ]
    linear_combination h16
  have h4 : 0 ≤ 4 * α * (α * e ^ 2 + β * a ^ 2 + γ * e * a) := by
    have := mul_nonneg (sub_nonneg.2 hdisc) (sq_nonneg a)
    linear_combination sq_nonneg (2 * α * e + γ * a) + this
  by_contra hneg
  push Not at hneg
  have : 4 * α * (α * e ^ 2 + β * a ^ 2 + γ * e * a) < 0 := mul_neg_of_pos_of_neg (by linarith) hneg
  linarith

/-- The B32 comparison at `s = 2`. -/
theorem core3 {X0 X2 k a b : ℝ} (h01 : 432 / 512 ≤ X0) (h02 : X0 ≤ 498 / 512)
    (h21 : -498 / 512 ≤ X2) (h22 : X2 ≤ -400 / 512) (hk1 : -16 / 512 ≤ k) (hk2 : k ≤ 16 / 512)
    (ha1 : -32 / 512 ≤ a) (ha2 : a ≤ 32 / 512) (hb1 : 348 / 512 ≤ b) (hb2 : b ≤ 465 / 512) :
    2 * ((1 + b ^ 2) * (1 + ((X0 - X2) / 2) ^ 2 + k ^ 2) /
        (4 * (((X0 - X2) / 2) ^ 2 + (b - k) ^ 2))) ≤
      (1 + a ^ 2 + b ^ 2) * (1 + X0 ^ 2 + k ^ 2) / (4 * ((X0 - a) ^ 2 + (b - k) ^ 2)) +
      (1 + a ^ 2 + b ^ 2) * (1 + X2 ^ 2 + k ^ 2) / (4 * ((X2 - a) ^ 2 + (b - k) ^ 2)) := by
  have hN := numer3_nonneg (x := (X0 - X2) / 2) (e := (X0 + X2) / 2 - a) (a := a) (b := b)
    (K := b - k) (k := k) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) ha1 ha2 hb1 hb2
  obtain ⟨E, hE'⟩ : ∃ E, E = ((X0 - X2) / 2) ^ 2 + (b - k) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Dp, hDp'⟩ : ∃ D, D = (X0 - a) ^ 2 + (b - k) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Dm, hDm'⟩ : ∃ D, D = (X2 - a) ^ 2 + (b - k) ^ 2 := ⟨_, rfl⟩
  have hbk : 0 < b - k := by linarith
  have hE : 0 < E := by
    have : 0 < (X0 - X2) / 2 := by linarith
    rw [hE']
    positivity
  have hDp : 0 < Dp := by rw [hDp']; positivity
  have hDm : 0 < Dm := by rw [hDm']; positivity
  rw [← hE', ← hDp', ← hDm']
  have hpoly : (1 + a ^ 2 + b ^ 2) * (1 + X0 ^ 2 + k ^ 2) * (E * Dm) +
      (1 + a ^ 2 + b ^ 2) * (1 + X2 ^ 2 + k ^ 2) * (E * Dp) -
      2 * ((1 + b ^ 2) * (1 + ((X0 - X2) / 2) ^ 2 + k ^ 2)) * (Dp * Dm) =
      numer3 ((X0 - X2) / 2) ((X0 + X2) / 2 - a) a b (b - k) k := by
    rw [hE', hDp', hDm', numer3]
    ring
  have hA : (1 + a ^ 2 + b ^ 2) * (1 + X0 ^ 2 + k ^ 2) / (4 * Dp) * (4 * E * Dp * Dm) =
      (1 + a ^ 2 + b ^ 2) * (1 + X0 ^ 2 + k ^ 2) * (E * Dm) := by
    field_simp
  have hB : (1 + a ^ 2 + b ^ 2) * (1 + X2 ^ 2 + k ^ 2) / (4 * Dm) * (4 * E * Dp * Dm) =
      (1 + a ^ 2 + b ^ 2) * (1 + X2 ^ 2 + k ^ 2) * (E * Dp) := by
    field_simp
  have hC : (1 + b ^ 2) * (1 + ((X0 - X2) / 2) ^ 2 + k ^ 2) / (4 * E) * (4 * E * Dp * Dm) =
      (1 + b ^ 2) * (1 + ((X0 - X2) / 2) ^ 2 + k ^ 2) * (Dp * Dm) := by
    field_simp
  have hden : 0 < 4 * E * Dp * Dm := by positivity
  have key : 2 * ((1 + b ^ 2) * (1 + ((X0 - X2) / 2) ^ 2 + k ^ 2) / (4 * E)) * (4 * E * Dp * Dm) ≤
      ((1 + a ^ 2 + b ^ 2) * (1 + X0 ^ 2 + k ^ 2) / (4 * Dp) +
        (1 + a ^ 2 + b ^ 2) * (1 + X2 ^ 2 + k ^ 2) / (4 * Dm)) * (4 * E * Dp * Dm) := by
    rw [add_mul ((1 + a ^ 2 + b ^ 2) * (1 + X0 ^ 2 + k ^ 2) / (4 * Dp)), hA, hB,
      mul_assoc 2, hC]
    linarith
  exact le_of_mul_le_mul_right key hden

/-! ### Powers and chords -/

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

/-- `1 / chordSq` of two inverse stereographic images. -/
def invChord (a b : Plane) : ℝ := (1 + ‖a‖ ^ 2) * (1 + ‖b‖ ^ 2) / (4 * dist a b ^ 2)

theorem pairEnergy_eq {s : ℝ} (hs : 0 < s) {p : Parameters} {i j : Fin 5} {a b : Plane}
    (ha : avatar p i = inverseStereo a) (hb : avatar p j = inverseStereo b)
    (hab : 0 < dist a b) : pairEnergy s p i j = invChord a b ^ (s / 2) := by
  have hD : 0 < dist a b ^ 2 := pow_pos hab 2
  rw [pairEnergy, ha, hb, chordSq_inverseStereo, Task_G3_2.riesz_eq hs (by positivity), inv_div]
  rfl

theorem invChord_eq (a b : Plane) : invChord a b =
    (1 + (a 0 ^ 2 + a 1 ^ 2)) * (1 + (b 0 ^ 2 + b 1 ^ 2)) /
      (4 * ((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2)) := by
  rw [invChord, plane_norm_sq, plane_norm_sq, dist_eq_norm, plane_sub_norm_sq]

theorem dist_pos_of_ne {a b : Plane} (h : a 1 ≠ b 1) : 0 < dist a b := by
  rw [dist_eq_norm, ← sq_lt_sq₀ (le_refl 0) (norm_nonneg _), plane_sub_norm_sq]
  have : 0 < (a 1 - b 1) ^ 2 := by
    have : a 1 - b 1 ≠ 0 := sub_ne_zero.2 h
    positivity
  nlinarith [sq_nonneg (a 0 - b 0)]

theorem frac_pos {u v w : ℝ} (hu : 0 < u) (hw : w ≠ 0) : 0 < u / (4 * (v ^ 2 + w ^ 2)) := by
  positivity

/-- One group of B32 for every `s ≥ 2`, from the comparison at `s = 2`. -/
theorem group {s X0 X2 k a b : ℝ} (hs : 2 ≤ s) (h01 : 432 / 512 ≤ X0) (h02 : X0 ≤ 498 / 512)
    (h21 : -498 / 512 ≤ X2) (h22 : X2 ≤ -400 / 512) (hk1 : -16 / 512 ≤ k) (hk2 : k ≤ 16 / 512)
    (ha1 : -32 / 512 ≤ a) (ha2 : a ≤ 32 / 512) (hb1 : 348 / 512 ≤ b) (hb2 : b ≤ 465 / 512) :
    2 * ((1 + b ^ 2) * (1 + ((X0 - X2) / 2) ^ 2 + k ^ 2) /
        (4 * (((X0 - X2) / 2) ^ 2 + (b - k) ^ 2))) ^ (s / 2) ≤
      ((1 + a ^ 2 + b ^ 2) * (1 + X0 ^ 2 + k ^ 2) / (4 * ((X0 - a) ^ 2 + (b - k) ^ 2))) ^ (s / 2) +
      ((1 + a ^ 2 + b ^ 2) * (1 + X2 ^ 2 + k ^ 2) / (4 * ((X2 - a) ^ 2 + (b - k) ^ 2))) ^ (s / 2) :=
  rpow_add_ge (by linarith) (by positivity) (by positivity)
    (frac_pos (by positivity) (by intro h0; linarith))
    (core3 h01 h02 h21 h22 hk1 hk2 ha1 ha2 hb1 hb2)

/-! ### The delivery -/

/-- G3-3: B32 for both pairs of cross chords, for every `s ≥ 2`. -/
theorem proof : FivePointEnergy.TaskStatements.G3.G3_3 := by
  intro p hp s hs
  obtain ⟨-, h00, h01, h10, h11, h20, h21, h30, h31, hk⟩ := hp
  simp only [Set.mem_Icc] at h00 h01 h10 h11 h20 h21 h30 h31
  have hs0 : 0 < s := by linarith
  -- The avatars before and after the horizontal step.
  have hp0 : avatar p 0 = inverseStereo (p 0) := avatar_castSucc p 0
  have hp1 : avatar p 1 = inverseStereo (p 1) := avatar_castSucc p 1
  have hp2 : avatar p 2 = inverseStereo (p 2) := avatar_castSucc p 2
  have hp3 : avatar p 3 = inverseStereo (p 3) := avatar_castSucc p 3
  have hq0 : avatar (horizontalStep p) 0 =
      inverseStereo (plane ((p 0 0 - p 2 0) / 2) (p 0 1)) := avatar_castSucc _ 0
  have hq1 : avatar (horizontalStep p) 1 = inverseStereo (plane 0 (p 1 1)) := avatar_castSucc _ 1
  have hq2 : avatar (horizontalStep p) 2 =
      inverseStereo (plane (-((p 0 0 - p 2 0) / 2)) (p 2 1)) := avatar_castSucc _ 2
  have hq3 : avatar (horizontalStep p) 3 = inverseStereo (plane 0 (p 3 1)) := avatar_castSucc _ 3
  -- Every chord joins points of different heights.
  have d10 : 0 < dist (p 1) (p 0) := dist_pos_of_ne (by intro h; linarith [h11.2, h01.1])
  have d12 : 0 < dist (p 1) (p 2) := dist_pos_of_ne (by intro h; linarith [h11.2, h21.1])
  have d30 : 0 < dist (p 3) (p 0) := dist_pos_of_ne (by intro h; linarith [h31.1, h01.2])
  have d32 : 0 < dist (p 3) (p 2) := dist_pos_of_ne (by intro h; linarith [h31.1, h21.2])
  have e10 : 0 < dist (plane 0 (p 1 1)) (plane ((p 0 0 - p 2 0) / 2) (p 0 1)) :=
    dist_pos_of_ne (by simp only [plane_one]; intro h; linarith [h11.2, h01.1])
  have e12 : 0 < dist (plane 0 (p 1 1)) (plane (-((p 0 0 - p 2 0) / 2)) (p 2 1)) :=
    dist_pos_of_ne (by simp only [plane_one]; intro h; linarith [h11.2, h21.1])
  have e30 : 0 < dist (plane 0 (p 3 1)) (plane ((p 0 0 - p 2 0) / 2) (p 0 1)) :=
    dist_pos_of_ne (by simp only [plane_one]; intro h; linarith [h31.1, h01.2])
  have e32 : 0 < dist (plane 0 (p 3 1)) (plane (-((p 0 0 - p 2 0) / 2)) (p 2 1)) :=
    dist_pos_of_ne (by simp only [plane_one]; intro h; linarith [h31.1, h21.2])
  simp only [crossEnergy]
  rw [pairEnergy_eq hs0 hp1 hp0 d10, pairEnergy_eq hs0 hp1 hp2 d12,
    pairEnergy_eq hs0 hp3 hp0 d30, pairEnergy_eq hs0 hp3 hp2 d32,
    pairEnergy_eq hs0 hq1 hq0 e10, pairEnergy_eq hs0 hq1 hq2 e12,
    pairEnergy_eq hs0 hq3 hq0 e30, pairEnergy_eq hs0 hq3 hq2 e32]
  -- The chords in the forms of `group`, with the shared height `p 0 1 = p 2 1`.
  have v10 : invChord (p 1) (p 0) =
      (1 + p 1 0 ^ 2 + (-p 1 1) ^ 2) * (1 + p 0 0 ^ 2 + (-p 0 1) ^ 2) /
        (4 * ((p 0 0 - p 1 0) ^ 2 + (-p 1 1 - -p 0 1) ^ 2)) := by
    rw [invChord_eq]; ring
  have v12 : invChord (p 1) (p 2) =
      (1 + p 1 0 ^ 2 + (-p 1 1) ^ 2) * (1 + p 2 0 ^ 2 + (-p 0 1) ^ 2) /
        (4 * ((p 2 0 - p 1 0) ^ 2 + (-p 1 1 - -p 0 1) ^ 2)) := by
    rw [invChord_eq, ← hk]; ring
  have w10 : invChord (plane 0 (p 1 1)) (plane ((p 0 0 - p 2 0) / 2) (p 0 1)) =
      (1 + (-p 1 1) ^ 2) * (1 + ((p 0 0 - p 2 0) / 2) ^ 2 + (-p 0 1) ^ 2) /
        (4 * (((p 0 0 - p 2 0) / 2) ^ 2 + (-p 1 1 - -p 0 1) ^ 2)) := by
    rw [invChord_eq]; simp only [plane_zero, plane_one]; ring
  have w12 : invChord (plane 0 (p 1 1)) (plane (-((p 0 0 - p 2 0) / 2)) (p 2 1)) =
      (1 + (-p 1 1) ^ 2) * (1 + ((p 0 0 - p 2 0) / 2) ^ 2 + (-p 0 1) ^ 2) /
        (4 * (((p 0 0 - p 2 0) / 2) ^ 2 + (-p 1 1 - -p 0 1) ^ 2)) := by
    rw [invChord_eq]; simp only [plane_zero, plane_one]; rw [← hk]; ring
  have v30 : invChord (p 3) (p 0) = (1 + p 3 0 ^ 2 + p 3 1 ^ 2) * (1 + p 0 0 ^ 2 + p 0 1 ^ 2) /
      (4 * ((p 0 0 - p 3 0) ^ 2 + (p 3 1 - p 0 1) ^ 2)) := by
    rw [invChord_eq]; ring
  have v32 : invChord (p 3) (p 2) = (1 + p 3 0 ^ 2 + p 3 1 ^ 2) * (1 + p 2 0 ^ 2 + p 0 1 ^ 2) /
      (4 * ((p 2 0 - p 3 0) ^ 2 + (p 3 1 - p 0 1) ^ 2)) := by
    rw [invChord_eq, ← hk]; ring
  have w30 : invChord (plane 0 (p 3 1)) (plane ((p 0 0 - p 2 0) / 2) (p 0 1)) =
      (1 + p 3 1 ^ 2) * (1 + ((p 0 0 - p 2 0) / 2) ^ 2 + p 0 1 ^ 2) /
        (4 * (((p 0 0 - p 2 0) / 2) ^ 2 + (p 3 1 - p 0 1) ^ 2)) := by
    rw [invChord_eq]; simp only [plane_zero, plane_one]; ring
  have w32 : invChord (plane 0 (p 3 1)) (plane (-((p 0 0 - p 2 0) / 2)) (p 2 1)) =
      (1 + p 3 1 ^ 2) * (1 + ((p 0 0 - p 2 0) / 2) ^ 2 + p 0 1 ^ 2) /
        (4 * (((p 0 0 - p 2 0) / 2) ^ 2 + (p 3 1 - p 0 1) ^ 2)) := by
    rw [invChord_eq]; simp only [plane_zero, plane_one]; rw [← hk]; ring
  rw [v10, v12, w10, w12, v30, v32, w30, w32]
  have g1 := group (s := s) (X0 := p 0 0) (X2 := p 2 0) (k := -p 0 1) (a := p 1 0) (b := -p 1 1)
    hs (by linarith [h00.1]) (by linarith [h00.2]) (by linarith [h20.1]) (by linarith [h20.2])
    (by linarith [h01.2]) (by linarith [h01.1]) (by linarith [h10.1]) (by linarith [h10.2])
    (by linarith [h11.2]) (by linarith [h11.1])
  have g3 := group (s := s) (X0 := p 0 0) (X2 := p 2 0) (k := p 0 1) (a := p 3 0) (b := p 3 1)
    hs (by linarith [h00.1]) (by linarith [h00.2]) (by linarith [h20.1]) (by linarith [h20.2])
    (by linarith [h01.1]) (by linarith [h01.2]) (by linarith [h30.1]) (by linarith [h30.2])
    (by linarith [h31.1]) (by linarith [h31.2])
  constructor <;> linarith

end FivePointEnergy.Tasks.G3.Task_G3_3
