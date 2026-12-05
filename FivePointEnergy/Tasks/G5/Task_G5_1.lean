module

public import FivePointEnergy.TaskStatements.G5
public import FivePointEnergy.Geometry.EnergyEstimateInput
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # G5-1: cut circles, short arcs and the distance to the vertex hull (Schwartz v4 §8.2, §9.6)

Delivery for `FivePointEnergy.Tasks.G5.Task_G5_1.proof`, target path
`FivePointEnergy/Tasks/G5/Task_G5_1.lean`.

For every admissible block `B`, every component `i : Fin 5` and every sphere point `v` of that
component there are convex corner weights `w : Corner → ℝ` with
`‖(v : E3) - ∑ a, w a • (B.sphereCorner i a : E3)‖ ≤ B.delta i` (Lemmas 9.7–9.8, eq. (114)–(115)).

## Method (执行说明 G5-1)

* `sliceCircle A t = ((A - t²)/(A + t²), 2t√A/(A + t²))` parametrises the unit circle. The
  inverse stereographic image of a slice with fixed first coordinate `c` is
  `axisSliceCenter 0 c + sliceEmbed c (sliceCircle (1 + c²) t)`, where `sliceEmbed c` is linear
  with `‖sliceEmbed c z‖² = ‖z‖² / (1 + c²)`; `sliceEmbed2` is the analogue for a fixed second
  coordinate. All slice points are coplanar, so the arc–chord estimate is proved in the plane.
* `exists_chord_point` is the short-arc chord lemma on the unit circle: if `x, u, v` are unit
  vectors with `E(x,u) + E(x,v) ≤ E(u,v)` and `|E(x,u) - E(x,v)| ≤ E(u,v)` (`E` squared
  distances), the orthogonal projection of `x` onto the chord is `(1 - λ) • u + λ • v` for some
  `λ ∈ [0, 1]` and lies within `1 - ‖m‖` of `x` (`m` the chord midpoint), which is at most
  `chiSq 2 (‖u - v‖²)`: with `r = ‖m‖`, `1 - r ≤ (1 - r²)/2 + (1 - r²)²/2` since
  `r (r - 1)² (r + 2) ≥ 0`. For the slice circle of diameter `2/√A` this gives
  `chiSq 2 (A • s)/√A`, which is below `chiSq 1 s` whenever `A ≤ 4`.
* For the slice circle `A = 1 + c²` the two hypotheses of the chord lemma are polynomial
  identities: `E(t,a) + E(t,b) - E(a,b)` is `8A(t-a)(t-b)(A + ab)` over the common denominator,
  and `E(a,b) - |E(t,a) - E(t,b)|` is `8A(b-a)` times `(b-t)(A+at)` or `(t-a)(A+bt)`; all are
  nonnegative when `a ≤ t ≤ b` and `ab ≥ 0` (closed quadrant).
* A vertical slice chord is at most the larger of the two parallel edges because the chord
  denominators grow with the squared fixed coordinate and, since `B.lower • B.upper ≥ 0`, the
  interval does not straddle `0` (`sq_le_sq_of_same_sign`).
* `square_hull` performs the two-step convex combination: along the vertical chord with weight
  `λ`, then along the two horizontal edges with weights `μ, ν`; `convex_comb_dist` averages the
  two edge errors and `squareWeights` lists the four corner weights, which sum to one. The first
  component is a segment on the axis (`segment_hull`, `c = 0`, `A = 1`, error `chiSq 2` of the
  diameter); the north pole takes unit weights with zero error.
-/

@[expose] public section

noncomputable section

open scoped BigOperators InnerProductSpace

namespace FivePointEnergy.Tasks.G5.Task_G5_1

open FivePointEnergy (plane_norm_sq plane_sub_norm_sq)
open FivePointEnergy.Contracts (Corner chiSq Block maxOver)
open FivePointEnergy.TaskStatements.G5 (ConvexWeights weightedCorner HullWeights InComponent)
private theorem plane_inner (w m : Plane) : ⟪w, m⟫_ℝ = w 0 * m 0 + w 1 * m 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

private theorem plane_lagrange (w m : Plane) :
    ‖w‖ ^ 2 * ‖m‖ ^ 2 = ⟪w, m⟫_ℝ ^ 2 + (w 0 * m 1 - w 1 * m 0) ^ 2 := by
  rw [plane_norm_sq, plane_norm_sq, plane_inner]
  ring

private theorem plane_perp_parallel {w m D : Plane} (hD : D ≠ 0)
    (hw : ⟪w, D⟫_ℝ = 0) (hm : ⟪m, D⟫_ℝ = 0) : ⟪w, m⟫_ℝ ^ 2 = ‖w‖ ^ 2 * ‖m‖ ^ 2 := by
  rw [plane_inner] at hw hm
  have h1 : (w 0 * m 1 - w 1 * m 0) * D 0 = 0 := by
    linear_combination m 1 * hw - w 1 * hm
  have h2 : (w 0 * m 1 - w 1 * m 0) * D 1 = 0 := by
    linear_combination w 0 * hm - m 0 * hw
  have hz : w 0 * m 1 - w 1 * m 0 = 0 := by
    by_contra h
    have e0 : D 0 = 0 := (mul_eq_zero.mp h1).resolve_left h
    have e1 : D 1 = 0 := (mul_eq_zero.mp h2).resolve_left h
    exact hD (by ext i; fin_cases i <;> simp [e0, e1])
  rw [plane_lagrange, plane_inner, hz]
  ring

private theorem chiSq_two (s : ℝ) : chiSq 2 s = s / 8 + s ^ 2 / 32 := by
  unfold chiSq
  ring

/-- Sign trick: a closed interval not straddling `0` has its min square at an endpoint. -/
private theorem sq_le_sq_of_same_sign {l c u : ℝ} (hlc : l ≤ c) (hcu : c ≤ u) (hlu : 0 ≤ l * u) :
    l ^ 2 ≤ c ^ 2 ∨ u ^ 2 ≤ c ^ 2 := by
  by_cases hl : 0 ≤ l
  · have hu : 0 ≤ u := by
      rcases eq_or_lt_of_le hl with h | h
      · subst h; linarith
      · exact nonneg_of_mul_nonneg_right hlu h
    exact Or.inl ((sq_le_sq₀ hl (hl.trans hlc)).mpr hlc)
  · have hl' : l < 0 := lt_of_not_ge hl
    have hu : u ≤ 0 := nonpos_of_mul_nonneg_right hlu hl'
    have hc : c ≤ 0 := hcu.trans hu
    have h := (sq_le_sq₀ (neg_nonneg.mpr hu) (neg_nonneg.mpr hc)).mpr (neg_le_neg hcu)
    simp only [neg_sq] at h
    exact Or.inr h

private def sliceCircle (A t : ℝ) : Plane :=
  plane ((A - t ^ 2) / (A + t ^ 2)) (2 * t * Real.sqrt A / (A + t ^ 2))

private theorem sliceCircle_norm (A t : ℝ) (hA : 0 < A) : ‖sliceCircle A t‖ = 1 := by
  have hs : (Real.sqrt A) ^ 2 = A := Real.sq_sqrt (le_of_lt hA)
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [sliceCircle, plane_norm_sq]
  simp only [plane_zero, plane_one, div_pow]
  have hd : (A + t ^ 2) ^ 2 ≠ 0 := by positivity
  field_simp [hd]
  rw [hs]
  ring

private theorem sliceCircle_dist_sq (A t t' : ℝ) (hA : 0 < A) :
    ‖sliceCircle A t - sliceCircle A t'‖ ^ 2 = 4 * A * (t - t') ^ 2 / ((A + t ^ 2) * (A + t' ^ 2)) := by
  have h1 : (A + t ^ 2) ≠ 0 := by positivity
  have h2 : (A + t' ^ 2) ≠ 0 := by positivity
  rw [sliceCircle, sliceCircle, plane_sub_norm_sq]
  simp only [plane_zero, plane_one]
  rw [eq_div_iff (mul_ne_zero h1 h2)]
  have hs : (Real.sqrt A) ^ 2 = A := Real.sq_sqrt (le_of_lt hA)
  field_simp [h1, h2]
  rw [hs]
  ring

/-- Same-sign intervals: `a ≤ t ≤ b` with `a b ≥ 0` forces `a t, b t ≥ 0`. -/
private theorem mul_nonneg_of_same_sign_interval {a t b : ℝ} (hat : a ≤ t) (htb : t ≤ b)
    (hab : 0 ≤ a * b) : 0 ≤ a * t ∧ 0 ≤ b * t := by
  by_cases ha : 0 ≤ a
  · have hb : 0 ≤ b := by
      rcases eq_or_lt_of_le ha with h | h
      · subst h; linarith
      · exact nonneg_of_mul_nonneg_right hab h
    have ht : 0 ≤ t := ha.trans hat
    exact ⟨mul_nonneg ha ht, mul_nonneg hb ht⟩
  · have ha' : a < 0 := lt_of_not_ge ha
    have hb : b ≤ 0 := nonpos_of_mul_nonneg_right hab ha'
    have ht : t ≤ 0 := htb.trans hb
    exact ⟨mul_nonneg_of_nonpos_of_nonpos ha'.le ht, mul_nonneg_of_nonpos_of_nonpos hb ht⟩

private theorem sliceCircle_cond1 (A a t b : ℝ) (hA : 0 < A) (hat : a ≤ t) (htb : t ≤ b)
    (hab : 0 ≤ a * b) :
    ‖sliceCircle A t - sliceCircle A a‖ ^ 2 + ‖sliceCircle A t - sliceCircle A b‖ ^ 2 ≤
      ‖sliceCircle A a - sliceCircle A b‖ ^ 2 := by
  rw [sliceCircle_dist_sq A t a hA, sliceCircle_dist_sq A t b hA, sliceCircle_dist_sq A a b hA]
  have h1 : (0:ℝ) < A + a ^ 2 := by positivity
  have h2 : (0:ℝ) < A + b ^ 2 := by positivity
  have h3 : (0:ℝ) < A + t ^ 2 := by positivity
  have hnonneg : 0 ≤ -8 * A * (t - a) * (t - b) * (A + a * b) /
      ((A + t ^ 2) * (A + a ^ 2) * (A + b ^ 2)) := by
    apply div_nonneg
    · have h4 : 0 ≤ A + a * b := by linarith
      have h5 : 0 ≤ t - a := sub_nonneg.mpr hat
      have h6 : t - b ≤ 0 := sub_nonpos.mpr htb
      have h7 : (t - a) * (t - b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h5 h6
      have h9 : A * ((t - a) * (t - b)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ A from hA.le) h7
      have h10 : 0 ≤ (-(2 : ℝ)) * (A * ((t - a) * (t - b))) :=
        mul_nonneg_of_nonpos_of_nonpos (show (-(2 : ℝ)) ≤ 0 by norm_num) h9
      nlinarith [mul_nonneg h10 h4]
    · positivity
  have key : 4 * A * (a - b) ^ 2 / ((A + a ^ 2) * (A + b ^ 2)) -
      (4 * A * (t - a) ^ 2 / ((A + t ^ 2) * (A + a ^ 2)) +
      4 * A * (t - b) ^ 2 / ((A + t ^ 2) * (A + b ^ 2))) =
      -8 * A * (t - a) * (t - b) * (A + a * b) / ((A + t ^ 2) * (A + a ^ 2) * (A + b ^ 2)) := by
    field_simp [h1.ne', h2.ne', h3.ne']
    ring
  linarith

private theorem sliceCircle_cond2 (A a t b : ℝ) (hA : 0 < A) (hat : a ≤ t) (htb : t ≤ b)
    (hab : 0 ≤ a * b) :
    |‖sliceCircle A t - sliceCircle A a‖ ^ 2 - ‖sliceCircle A t - sliceCircle A b‖ ^ 2| ≤
      ‖sliceCircle A a - sliceCircle A b‖ ^ 2 := by
  rw [sliceCircle_dist_sq A t a hA, sliceCircle_dist_sq A t b hA, sliceCircle_dist_sq A a b hA]
  rw [abs_le]
  have h1 : (0:ℝ) < A + a ^ 2 := by positivity
  have h2 : (0:ℝ) < A + b ^ 2 := by positivity
  have h3 : (0:ℝ) < A + t ^ 2 := by positivity
  obtain ⟨hat', hbt'⟩ := mul_nonneg_of_same_sign_interval hat htb hab
  have hba : 0 ≤ b - a := sub_nonneg.mpr (hat.trans htb)
  have hbt : 0 ≤ b - t := sub_nonneg.mpr htb
  have hta : 0 ≤ t - a := sub_nonneg.mpr hat
  have key1 : 4 * A * (a - b) ^ 2 / ((A + a ^ 2) * (A + b ^ 2)) -
      (4 * A * (t - a) ^ 2 / ((A + t ^ 2) * (A + a ^ 2)) -
      4 * A * (t - b) ^ 2 / ((A + t ^ 2) * (A + b ^ 2))) =
      8 * A * (b - a) * (b - t) * (A + a * t) / ((A + t ^ 2) * (A + a ^ 2) * (A + b ^ 2)) := by
    field_simp [h1.ne', h2.ne', h3.ne']
    ring
  have key2 : 4 * A * (a - b) ^ 2 / ((A + a ^ 2) * (A + b ^ 2)) +
      (4 * A * (t - a) ^ 2 / ((A + t ^ 2) * (A + a ^ 2)) -
      4 * A * (t - b) ^ 2 / ((A + t ^ 2) * (A + b ^ 2))) =
      8 * A * (b - a) * (t - a) * (A + b * t) / ((A + t ^ 2) * (A + a ^ 2) * (A + b ^ 2)) := by
    field_simp [h1.ne', h2.ne', h3.ne']
    ring
  have hn1 : 0 ≤ 8 * A * (b - a) * (b - t) * (A + a * t) /
      ((A + t ^ 2) * (A + a ^ 2) * (A + b ^ 2)) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (show 0 ≤ 8 * A by positivity) hba) hbt) (by linarith)) (by positivity)
  have hn2 : 0 ≤ 8 * A * (b - a) * (t - a) * (A + b * t) /
      ((A + t ^ 2) * (A + a ^ 2) * (A + b ^ 2)) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (show 0 ≤ 8 * A by positivity) hba) hta) (by linarith)) (by positivity)
  constructor
  · linarith [key1, hn1]
  · linarith [key2, hn2]

/-- Enumeration of the four corners. -/
private theorem corner_sum {M : Type*} [AddCommMonoid M] (f : Corner → M) :
    ∑ a, f a = f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  have hcanon : ∀ a : Corner, (![a 0, a 1] : Corner) = a := by
    intro a; ext i; fin_cases i <;> rfl
  rw [Fintype.sum_equiv
      { toFun := fun a => (a 0, a 1)
        invFun := fun p => ![p.1, p.2]
        left_inv := fun a => hcanon a
        right_inv := by intro p; cases p; rfl }
      f (fun p => f ![p.1, p.2]) (fun a => (congrArg f (hcanon a)).symm)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  abel

/-- Numerical bound: the sagitta bound of a unit circle is below chiSq 2 of the chord. -/
private theorem sagitta_le_chiSq_two {r : ℝ} (hr0 : 0 ≤ r) :
    1 - r ≤ chiSq 2 (4 * (1 - r ^ 2)) := by
  rw [chiSq_two]
  have key : 0 ≤ r * (r - 1) ^ 2 * (r + 2) :=
    mul_nonneg (mul_nonneg hr0 (sq_nonneg _)) (by linarith)
  nlinarith

/-- Inner product of two unit vectors in terms of their distance. -/
private theorem unit_inner_dist (p q : Plane) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    2 * ⟪p, q⟫_ℝ = 2 - ‖p - q‖ ^ 2 := by
  rw [norm_sub_sq_real, hp, hq]; ring

private theorem chord_mid_inner (u v : Plane) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ⟪(1 / 2 : ℝ) • (u + v), (1 / 2 : ℝ) • (v - u)⟫_ℝ = 0 := by
  simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
    one_div]
  rw [real_inner_comm v u, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hv]
  ring

private theorem chord_mid_x_inner (x u v : Plane) (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ⟪x, (1 / 2 : ℝ) • (u + v)⟫_ℝ = 1 - (‖x - u‖ ^ 2 + ‖x - v‖ ^ 2) / 4 := by
  simp only [real_inner_smul_right, inner_add_right, one_div]
  have e1 := unit_inner_dist x u hx hu
  have e2 := unit_inner_dist x v hx hv
  linarith

private theorem chord_mid_norm (u v : Plane) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖(1 / 2 : ℝ) • (u + v)‖ ^ 2 = 1 - ‖u - v‖ ^ 2 / 4 := by
  rw [norm_smul, show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num, mul_pow, norm_add_sq_real, hu, hv]
  have e := unit_inner_dist u v hu hv
  nlinarith

private theorem chord_half_x_inner (x u v : Plane) (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ⟪x, (1 / 2 : ℝ) • (v - u)⟫_ℝ = (‖x - u‖ ^ 2 - ‖x - v‖ ^ 2) / 4 := by
  simp only [real_inner_smul_right, inner_sub_right, one_div]
  have e1 := unit_inner_dist x u hx hu
  have e2 := unit_inner_dist x v hx hv
  linarith

private theorem chord_half_norm (u v : Plane) : ‖(1 / 2 : ℝ) • (v - u)‖ ^ 2 = ‖u - v‖ ^ 2 / 4 := by
  rw [norm_smul, show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num, sq, ← norm_sub_rev u v]
  ring

/-- Distance identity for the orthogonal projection onto the chord line. -/
private theorem chord_dist_sq (x m D : Plane) (hx : ‖x‖ = 1) (hmD : ⟪m, D⟫_ℝ = 0) (s : ℝ)
    (hs : s * ‖D‖ ^ 2 = ⟪x, D⟫_ℝ) :
    ‖x - (m + s • D)‖ ^ 2 = 1 - 2 * ⟪x, m⟫_ℝ + ‖m‖ ^ 2 - s ^ 2 * ‖D‖ ^ 2 := by
  have e1 : x - (m + s • D) = (x - m) - s • D := by module
  rw [e1, norm_sub_sq_real, norm_sub_sq_real, hx]
  have e2 : ⟪x - m, s • D⟫_ℝ = s ^ 2 * ‖D‖ ^ 2 := by
    rw [real_inner_smul_right, inner_sub_left, hmD, sub_zero, ← hs]
    ring
  have e3 : ‖s • D‖ ^ 2 = s ^ 2 * ‖D‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, sq]; nlinarith [sq_abs s]
  rw [e2, e3]; ring

/-- The projection point is within the sagitta bound `1 - ‖m‖` of the arc point. -/
private theorem chord_dist_le (x m D : Plane) (hD : D ≠ 0) (hx : ‖x‖ = 1) (hmD : ⟪m, D⟫_ℝ = 0)
    (hge : ‖m‖ ^ 2 ≤ ⟪x, m⟫_ℝ) (hle : ⟪x, m⟫_ℝ ≤ ‖m‖) (hr1 : ‖m‖ ≤ 1) (s : ℝ)
    (hs : s * ‖D‖ ^ 2 = ⟪x, D⟫_ℝ) :
    ‖x - (m + s • D)‖ ≤ 1 - ‖m‖ := by
  have hdist := chord_dist_sq x m D hx hmD s hs
  apply (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp
  by_cases hm0 : m = 0
  · rw [hm0] at hdist ⊢
    simp only [norm_zero, inner_zero_right, mul_zero, sub_zero, zero_add, one_pow]
      at hdist ⊢
    nlinarith [sq_nonneg (s * ‖D‖)]
  · have hm2pos : 0 < ‖m‖ ^ 2 := by
      have : ‖m‖ ≠ 0 := fun h => hm0 (norm_eq_zero.mp h)
      positivity
    have hw : ⟪x - (m + s • D), D⟫_ℝ = 0 := by
      rw [inner_sub_left, inner_add_left, real_inner_smul_left, hmD, zero_add,
        real_inner_self_eq_norm_sq, ← hs]
      ring
    have hmD' : ⟪D, m⟫_ℝ = 0 := by rw [real_inner_comm]; exact hmD
    have hpar := plane_perp_parallel (w := x - (m + s • D)) (m := m) hD hw hmD
    have hxy : ⟪x - (m + s • D), m⟫_ℝ = ⟪x, m⟫_ℝ - ‖m‖ ^ 2 := by
      rw [inner_sub_left, inner_add_left, real_inner_smul_left, hmD', mul_zero,
        add_zero, real_inner_self_eq_norm_sq]
    rw [hxy] at hpar
    have hd : ‖x - (m + s • D)‖ ^ 2 = (⟪x, m⟫_ℝ - ‖m‖ ^ 2) ^ 2 / ‖m‖ ^ 2 := by
      rw [eq_div_iff (ne_of_gt hm2pos)]; linarith [hpar]
    rw [hd]
    have hsq : (⟪x, m⟫_ℝ - ‖m‖ ^ 2) ^ 2 ≤ (‖m‖ - ‖m‖ ^ 2) ^ 2 :=
      (sq_le_sq₀ (by linarith) (by linarith)).mpr (by linarith)
    have hsplit : (‖m‖ - ‖m‖ ^ 2) ^ 2 = (1 - ‖m‖) ^ 2 * ‖m‖ ^ 2 := by ring
    rw [div_le_iff₀ hm2pos]
    nlinarith [hsq, hsplit]

/-- **Short-arc chord lemma (unit circle, in the plane).** -/
private theorem exists_chord_point {x u v : Plane} (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h1 : ‖x - u‖ ^ 2 + ‖x - v‖ ^ 2 ≤ ‖u - v‖ ^ 2)
    (h2 : |‖x - u‖ ^ 2 - ‖x - v‖ ^ 2| ≤ ‖u - v‖ ^ 2) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ ‖x - ((1 - lam) • u + lam • v)‖ ≤ chiSq 2 (‖u - v‖ ^ 2) := by
  obtain ⟨m, hm⟩ : ∃ m, m = (1 / 2 : ℝ) • (u + v) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = (1 / 2 : ℝ) • (v - u) := ⟨_, rfl⟩
  have hmD : ⟪m, D⟫_ℝ = 0 := by rw [hm, hD]; exact chord_mid_inner u v hu hv
  have hxm : ⟪x, m⟫_ℝ = 1 - (‖x - u‖ ^ 2 + ‖x - v‖ ^ 2) / 4 := by
    rw [hm]; exact chord_mid_x_inner x u v hx hu hv
  have hm2 : ‖m‖ ^ 2 = 1 - ‖u - v‖ ^ 2 / 4 := by rw [hm]; exact chord_mid_norm u v hu hv
  have hxD : ⟪x, D⟫_ℝ = (‖x - u‖ ^ 2 - ‖x - v‖ ^ 2) / 4 := by
    rw [hD]; exact chord_half_x_inner x u v hx hu hv
  have hD2 : ‖D‖ ^ 2 = ‖u - v‖ ^ 2 / 4 := by rw [hD]; exact chord_half_norm u v
  have hr : 0 ≤ ‖m‖ := norm_nonneg m
  have hr1 : ‖m‖ ≤ 1 := by nlinarith [sq_nonneg ‖u - v‖]
  have hxm_ge : ‖m‖ ^ 2 ≤ ⟪x, m⟫_ℝ := by rw [hxm, hm2]; linarith
  have hxm_le : ⟪x, m⟫_ℝ ≤ ‖m‖ := by
    have := real_inner_le_norm x m
    rw [hx, one_mul] at this
    exact this
  have hE : ‖u - v‖ ^ 2 = 4 * (1 - ‖m‖ ^ 2) := by rw [hm2]; ring
  have hnum : 1 - ‖m‖ ≤ chiSq 2 (‖u - v‖ ^ 2) := by rw [hE]; exact sagitta_le_chiSq_two hr
  by_cases huv : u = v
  · subst huv
    have hself : ‖u - u‖ ^ 2 = 0 := by simp
    have h0 : ‖x - u‖ ^ 2 = 0 := by nlinarith
    have hxu : x = u := by
      have := norm_sub_eq_zero_iff.mp ((sq_eq_zero_iff.mp h0))
      exact this
    refine ⟨0, le_rfl, by norm_num, ?_⟩
    rw [hxu]
    simp [chiSq_two]
  · have hEuvpos : 0 < ‖u - v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv))
    have hD2pos : 0 < ‖D‖ ^ 2 := by rw [hD2]; linarith
    have hDne : D ≠ 0 := by
      intro h
      apply huv
      have h2' : (2 : ℝ) • D = v - u := by rw [hD]; simp
      rw [h] at h2'
      simp at h2'
      exact (sub_eq_zero.mp h2'.symm).symm
    obtain ⟨s, hs⟩ : ∃ s, s = ⟪x, D⟫_ℝ / ‖D‖ ^ 2 := ⟨_, rfl⟩
    have hsdef : s * ‖D‖ ^ 2 = ⟪x, D⟫_ℝ := by rw [hs]; field_simp [ne_of_gt hD2pos]
    have hs' : s = (‖x - u‖ ^ 2 - ‖x - v‖ ^ 2) / ‖u - v‖ ^ 2 := by
      rw [hs, hxD, hD2]; field_simp [ne_of_gt hEuvpos]
    have hsabs : |s| ≤ 1 := by
      rw [hs', abs_div, abs_of_nonneg (sq_nonneg ‖u - v‖)]
      rw [div_le_one hEuvpos]
      exact h2
    obtain ⟨hs0, hs1⟩ := abs_le.mp hsabs
    refine ⟨(1 + s) / 2, by linarith, by linarith, ?_⟩
    have hcomb : ((1 - (1 + s) / 2) • u + ((1 + s) / 2) • v) = m + s • D := by
      rw [hm, hD]; module
    rw [hcomb]
    calc ‖x - (m + s • D)‖ ≤ 1 - ‖m‖ :=
          chord_dist_le x m D hDne hx hmD hxm_ge hxm_le hr1 s hsdef
      _ ≤ chiSq 2 (‖u - v‖ ^ 2) := hnum



/-! ### Embedding the slice circle into `E3` -/

/-- Linear embedding of the slice coordinates into `E3` for a fixed first coordinate `c`. -/
private def sliceEmbed (c : ℝ) : Plane →ₗ[ℝ] E3 where
  toFun z := (z 0 / (1 + c ^ 2)) • !₂[c, 0, -1] + (z 1 / Real.sqrt (1 + c ^ 2)) • !₂[0, 1, 0]
  map_add' := by
    intro z w
    simp only [PiLp.add_apply, add_div, add_smul]
    abel
  map_smul' := by
    intro r z
    simp only [PiLp.smul_apply, smul_eq_mul, mul_div_assoc]
    simp only [smul_add, ← smul_smul, RingHom.id_apply]

private theorem sliceEmbed_norm_sq (c : ℝ) (z : Plane) :
    ‖sliceEmbed c z‖ ^ 2 = ‖z‖ ^ 2 / (1 + c ^ 2) := by
  have hA : (0:ℝ) < 1 + c ^ 2 := by positivity
  have hs : (Real.sqrt (1 + c ^ 2)) ^ 2 = 1 + c ^ 2 := Real.sq_sqrt (le_of_lt hA)
  simp [sliceEmbed, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  field_simp [hA.ne']
  rw [hs]
  ring

private theorem inverseStereo_plane_eq (c t : ℝ) :
    (inverseStereo (plane c t) : E3) =
      FivePointEnergy.axisSliceCenter 0 c + sliceEmbed c (sliceCircle (1 + c ^ 2) t) := by
  have hA : (0:ℝ) < 1 + c ^ 2 := by positivity
  have hn : ‖plane c t‖ ^ 2 = c ^ 2 + t ^ 2 := by simp only [plane_norm_sq, plane_zero, plane_one]
  have h0 : (inverseStereo (plane c t) : E3) 0 =
      (FivePointEnergy.axisSliceCenter 0 c + sliceEmbed c (sliceCircle (1 + c ^ 2) t)) 0 := by
    rw [inverseStereo_coord_zero, hn]
    simp [FivePointEnergy.axisSliceCenter, axisSliceNormal, sliceEmbed, sliceCircle]
    field_simp [hA.ne', Real.sqrt_ne_zero'.mpr hA]
    ring
  have h1 : (inverseStereo (plane c t) : E3) 1 =
      (FivePointEnergy.axisSliceCenter 0 c + sliceEmbed c (sliceCircle (1 + c ^ 2) t)) 1 := by
    rw [inverseStereo_coord_one, hn]
    simp [FivePointEnergy.axisSliceCenter, axisSliceNormal, sliceEmbed, sliceCircle]
    field_simp [hA.ne', Real.sqrt_ne_zero'.mpr hA]
    ring
  have h2 : (inverseStereo (plane c t) : E3) 2 =
      (FivePointEnergy.axisSliceCenter 0 c + sliceEmbed c (sliceCircle (1 + c ^ 2) t)) 2 := by
    rw [inverseStereo_coord_two, hn]
    simp [FivePointEnergy.axisSliceCenter, axisSliceNormal, sliceEmbed, sliceCircle]
    field_simp [hA.ne', Real.sqrt_ne_zero'.mpr hA]
    ring
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Linear embedding of the slice coordinates into `E3` for a fixed second coordinate `c`. -/
private def sliceEmbed2 (c : ℝ) : Plane →ₗ[ℝ] E3 where
  toFun z := (z 0 / (1 + c ^ 2)) • !₂[0, c, -1] + (z 1 / Real.sqrt (1 + c ^ 2)) • !₂[1, 0, 0]
  map_add' := by
    intro z w
    simp only [PiLp.add_apply, add_div, add_smul]
    abel
  map_smul' := by
    intro r z
    simp only [PiLp.smul_apply, smul_eq_mul, mul_div_assoc]
    simp only [smul_add, ← smul_smul, RingHom.id_apply]

private theorem sliceEmbed2_norm_sq (c : ℝ) (z : Plane) :
    ‖sliceEmbed2 c z‖ ^ 2 = ‖z‖ ^ 2 / (1 + c ^ 2) := by
  have hA : (0:ℝ) < 1 + c ^ 2 := by positivity
  have hs : (Real.sqrt (1 + c ^ 2)) ^ 2 = 1 + c ^ 2 := Real.sq_sqrt (le_of_lt hA)
  simp [sliceEmbed2, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  field_simp [hA.ne']
  rw [hs]
  ring

private theorem inverseStereo_plane2_eq (c t : ℝ) :
    (inverseStereo (plane t c) : E3) =
      FivePointEnergy.axisSliceCenter 1 c + sliceEmbed2 c (sliceCircle (1 + c ^ 2) t) := by
  have hA : (0:ℝ) < 1 + c ^ 2 := by positivity
  have hn : ‖plane t c‖ ^ 2 = t ^ 2 + c ^ 2 := by simp only [plane_norm_sq, plane_zero, plane_one]
  have h0 : (inverseStereo (plane t c) : E3) 0 =
      (FivePointEnergy.axisSliceCenter 1 c + sliceEmbed2 c (sliceCircle (1 + c ^ 2) t)) 0 := by
    rw [inverseStereo_coord_zero, hn]
    simp [FivePointEnergy.axisSliceCenter, axisSliceNormal, sliceEmbed2, sliceCircle]
    field_simp [hA.ne', Real.sqrt_ne_zero'.mpr hA]
    ring
  have h1 : (inverseStereo (plane t c) : E3) 1 =
      (FivePointEnergy.axisSliceCenter 1 c + sliceEmbed2 c (sliceCircle (1 + c ^ 2) t)) 1 := by
    rw [inverseStereo_coord_one, hn]
    simp [FivePointEnergy.axisSliceCenter, axisSliceNormal, sliceEmbed2, sliceCircle]
    field_simp [hA.ne', Real.sqrt_ne_zero'.mpr hA]
    ring
  have h2 : (inverseStereo (plane t c) : E3) 2 =
      (FivePointEnergy.axisSliceCenter 1 c + sliceEmbed2 c (sliceCircle (1 + c ^ 2) t)) 2 := by
    rw [inverseStereo_coord_two, hn]
    simp [FivePointEnergy.axisSliceCenter, axisSliceNormal, sliceEmbed2, sliceCircle]
    field_simp [hA.ne', Real.sqrt_ne_zero'.mpr hA]
    ring
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! ### Transferring the chord lemma through a linear scaled isometry -/

private theorem exists_chord_approx {O : E3} {T : Plane →ₗ[ℝ] E3} {A : ℝ} (hA : 0 < A)
    (hT : ∀ z, ‖T z‖ ^ 2 = ‖z‖ ^ 2 / A) (a t b : ℝ) (hat : a ≤ t) (htb : t ≤ b)
    (hab : 0 ≤ a * b) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧
      ‖(O + T (sliceCircle A t) : E3) -
        ((1 - lam) • (O + T (sliceCircle A a) : E3) + lam • (O + T (sliceCircle A b) : E3))‖ ≤
        chiSq 2 (A * ‖(O + T (sliceCircle A a) : E3) - (O + T (sliceCircle A b) : E3)‖ ^ 2) /
          Real.sqrt A := by
  have hsqrt : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hnorm' : ∀ z, ‖T z‖ = ‖z‖ / Real.sqrt A := by
    intro z
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [hT z, div_pow, Real.sq_sqrt (le_of_lt hA)]
  have hsub : ∀ p q : Plane, (O + T p : E3) - (O + T q : E3) = T (p - q) := by
    intro p q
    rw [show (O + T p : E3) - (O + T q : E3) = T p - T q by abel, ← T.map_sub]
  have hcomb : ∀ lam : ℝ,
      ((1 - lam) • (O + T (sliceCircle A a) : E3) + lam • (O + T (sliceCircle A b) : E3)) =
        O + T ((1 - lam) • sliceCircle A a + lam • sliceCircle A b) := by
    intro lam
    simp only [T.map_add, T.map_smul]
    module
  obtain ⟨lam, h0, h1, hd⟩ := exists_chord_point (sliceCircle_norm A t hA)
    (sliceCircle_norm A a hA) (sliceCircle_norm A b hA)
    (sliceCircle_cond1 A a t b hA hat htb hab) (sliceCircle_cond2 A a t b hA hat htb hab)
  refine ⟨lam, h0, h1, ?_⟩
  rw [hcomb]
  have h1' : A * ‖(O + T (sliceCircle A a) : E3) - (O + T (sliceCircle A b) : E3)‖ ^ 2 =
      ‖sliceCircle A a - sliceCircle A b‖ ^ 2 := by
    rw [hsub, hT]; field_simp [hA.ne']
  rw [h1']
  have h2' : (O + T (sliceCircle A t) : E3) -
      (O + T ((1 - lam) • sliceCircle A a + lam • sliceCircle A b) : E3) =
      T (sliceCircle A t - ((1 - lam) • sliceCircle A a + lam • sliceCircle A b)) :=
    hsub _ _
  rw [h2', hnorm', div_le_div_iff₀ hsqrt hsqrt]
  exact mul_le_mul_of_nonneg_right hd hsqrt.le

/-- Fixed first coordinate: chord approximation along the vertical slice. -/
private theorem exists_chord_approx_v (c a t b : ℝ) (hat : a ≤ t) (htb : t ≤ b) (hab : 0 ≤ a * b) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧
      ‖(inverseStereo (plane c t) : E3) -
        ((1 - lam) • (inverseStereo (plane c a) : E3) + lam • (inverseStereo (plane c b) : E3))‖ ≤
        chiSq 2 ((1 + c ^ 2) * chordSq (inverseStereo (plane c a)) (inverseStereo (plane c b))) /
          Real.sqrt (1 + c ^ 2) := by
  have h := exists_chord_approx (O := FivePointEnergy.axisSliceCenter 0 c) (T := sliceEmbed c)
    (A := 1 + c ^ 2) (by positivity) (sliceEmbed_norm_sq c) a t b hat htb hab
  rw [← inverseStereo_plane_eq c t, ← inverseStereo_plane_eq c a, ← inverseStereo_plane_eq c b] at h
  simp only [chordSq, dist_eq_norm]
  exact h

/-- Fixed second coordinate: chord approximation along the horizontal slice. -/
private theorem exists_chord_approx_h (c a t b : ℝ) (hat : a ≤ t) (htb : t ≤ b) (hab : 0 ≤ a * b) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧
      ‖(inverseStereo (plane t c) : E3) -
        ((1 - lam) • (inverseStereo (plane a c) : E3) + lam • (inverseStereo (plane b c) : E3))‖ ≤
        chiSq 2 ((1 + c ^ 2) * chordSq (inverseStereo (plane a c)) (inverseStereo (plane b c))) /
          Real.sqrt (1 + c ^ 2) := by
  have h := exists_chord_approx (O := FivePointEnergy.axisSliceCenter 1 c) (T := sliceEmbed2 c)
    (A := 1 + c ^ 2) (by positivity) (sliceEmbed2_norm_sq c) a t b hat htb hab
  rw [← inverseStereo_plane2_eq c t, ← inverseStereo_plane2_eq c a, ← inverseStereo_plane2_eq c b] at h
  simp only [chordSq, dist_eq_norm]
  exact h

/-- The slice bound is below `chiSq 1` whenever the slice diameter is at least `1`. -/
private theorem sliceChi_le {A s : ℝ} (hA : 0 < A) (hA4 : A ≤ 4) (hs : 0 ≤ s) :
    chiSq 2 (A * s) / Real.sqrt A ≤ chiSq 1 s := by
  rw [chiSq_two]
  unfold chiSq
  have hr : Real.sqrt A ≤ 2 := by nlinarith [Real.sq_sqrt (le_of_lt hA)]
  have hsqrt : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hsq2 : (Real.sqrt A) ^ 2 = A := Real.sq_sqrt (le_of_lt hA)
  have hsq4 : ((Real.sqrt A) ^ 2) ^ 2 = A ^ 2 := by rw [hsq2]
  have hr3 : Real.sqrt A * (Real.sqrt A) ^ 3 ≤ 8 * Real.sqrt A := by
    nlinarith [mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg A), hsq2]
  rw [div_le_iff₀ hsqrt]
  have h1 : A * s / 8 ≤ s * Real.sqrt A / 4 := by
    nlinarith [mul_le_mul_of_nonneg_left hr (mul_nonneg hs (Real.sqrt_nonneg A)), hsq2]
  have h2 : (A * s) ^ 2 / 32 ≤ s ^ 2 * Real.sqrt A / 4 := by
    nlinarith [mul_le_mul_of_nonneg_left hr3 (sq_nonneg s), hsq4]
  nlinarith

/-! ### Comparing a slice chord with the parallel edges -/

private theorem chordSq_plane (x y x' y' : ℝ) :
    chordSq (inverseStereo (plane x y)) (inverseStereo (plane x' y')) =
      4 * ((x - x') ^ 2 + (y - y') ^ 2) / ((1 + x ^ 2 + y ^ 2) * (1 + x' ^ 2 + y' ^ 2)) := by
  rw [chordSq_inverseStereo, dist_eq_norm, plane_sub_norm_sq, plane_norm_sq, plane_norm_sq]
  simp only [plane_zero, plane_one, add_assoc]

private theorem denom_mono {A A' p q : ℝ} (hA' : 0 ≤ A') (hp : 0 ≤ p) (hq : 0 ≤ q) (h : A' ≤ A) :
    (A' + p) * (A' + q) ≤ (A + p) * (A + q) := by
  have hprod : 0 ≤ (A - A') * (A + A' + p + q) := mul_nonneg (sub_nonneg.mpr h) (by linarith)
  nlinarith

private theorem div_le_div_of_le_den {n d d' : ℝ} (hn : 0 ≤ n) (hd : 0 < d) (hdd : d ≤ d') :
    n / d' ≤ n / d :=
  (div_le_div_iff₀ (lt_of_lt_of_le hd hdd) hd).mpr (mul_le_mul_of_nonneg_left hdd hn)

private theorem chiSq_mono {s s' : ℝ} (h : s ≤ s') (hs : 0 ≤ s) : chiSq 1 s ≤ chiSq 1 s' := by
  unfold chiSq
  nlinarith [sq_nonneg s, sq_nonneg s',
    mul_nonneg (sub_nonneg.mpr h) (add_nonneg hs (sq_nonneg s'))]

private theorem chiSq_max {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) :
    chiSq 1 (max L R) = max (chiSq 1 L) (chiSq 1 R) := by
  rcases le_total L R with h | h
  · rw [max_eq_right h, max_eq_right (chiSq_mono h hL)]
  · rw [max_eq_left h, max_eq_left (chiSq_mono h hR)]

/-- A vertical slice chord is bounded by the larger of the two vertical edges. -/
private theorem chordSq_vertical_le {c l₀ u₀ l₁ u₁ : ℝ} (hlc : l₀ ≤ c) (hcu : c ≤ u₀) (hlu : 0 ≤ l₀ * u₀) :
    chordSq (inverseStereo (plane c l₁)) (inverseStereo (plane c u₁)) ≤
      max (chordSq (inverseStereo (plane l₀ l₁)) (inverseStereo (plane l₀ u₁)))
        (chordSq (inverseStereo (plane u₀ l₁)) (inverseStereo (plane u₀ u₁))) := by
  rw [chordSq_plane, chordSq_plane, chordSq_plane]
  simp only [sub_self]
  have hnum : (0:ℝ) ≤ 4 * (0 ^ 2 + (l₁ - u₁) ^ 2) := by positivity
  have hpos : ∀ x : ℝ, (0:ℝ) < (1 + x ^ 2 + l₁ ^ 2) * (1 + x ^ 2 + u₁ ^ 2) := by
    intro x; positivity
  rcases sq_le_sq_of_same_sign hlc hcu hlu with h | h
  · have hd := denom_mono (A := 1 + c ^ 2) (A' := 1 + l₀ ^ 2) (p := l₁ ^ 2) (q := u₁ ^ 2)
      (by positivity) (by positivity) (by positivity) (by linarith)
    exact le_trans (div_le_div_of_le_den hnum (hpos l₀) hd) (le_max_left _ _)
  · have hd := denom_mono (A := 1 + c ^ 2) (A' := 1 + u₀ ^ 2) (p := l₁ ^ 2) (q := u₁ ^ 2)
      (by positivity) (by positivity) (by positivity) (by linarith)
    exact le_trans (div_le_div_of_le_den hnum (hpos u₀) hd) (le_max_right _ _)

private theorem sq_le_three_of_abs_le {x : ℝ} (h₁ : -(3:ℝ)/2 ≤ x) (h₂ : x ≤ 3/2) : x ^ 2 ≤ 3 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ x + 3/2 by linarith)]

/-- The error of a square component in terms of its four edges. -/
private theorem delta_sq (B : Block) (j : Fin 3) :
    Block.delta B j.succ.castSucc =
      max (chiSq 1 (chordSq (B.sphereCorner j.succ.castSucc ![false, false])
          (B.sphereCorner j.succ.castSucc ![true, false])))
        (chiSq 1 (chordSq (B.sphereCorner j.succ.castSucc ![false, true])
          (B.sphereCorner j.succ.castSucc ![true, true]))) +
      max (chiSq 1 (chordSq (B.sphereCorner j.succ.castSucc ![false, false])
          (B.sphereCorner j.succ.castSucc ![false, true])))
        (chiSq 1 (chordSq (B.sphereCorner j.succ.castSucc ![true, false])
          (B.sphereCorner j.succ.castSucc ![true, true]))) := by
  have h1 : (j.succ.castSucc : Fin 5) ≠ Fin.last 4 := by
    rw [Fin.castSucc_succ]
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last] at hv
    omega
  have h2 : (j.succ.castSucc : Fin 5) ≠ 0 := by
    rw [Fin.castSucc_succ]; exact Fin.succ_ne_zero _
  simp only [Block.delta, h1, h2, ite_false, Bool.false_eq_true, ite_true, Bool.not_false]

private theorem delta_zero (B : Block) :
    Block.delta B (Fin.castSucc 0) = chiSq 2 (B.diameterSq (Fin.castSucc 0)) := by
  rw [Fin.castSucc_zero]
  simp only [Block.delta, show (0 : Fin 5) ≠ Fin.last 4 by decide, ite_false, ite_true]

/-- Corner coordinates as planar points. -/
private theorem corner_plane (B : Block) (i : Fin 4) (a : Corner) :
    B.corner i a = plane (if a 0 then B.upper i 0 else B.lower i 0)
      (if a 1 then B.upper i 1 else B.lower i 1) := by
  ext d
  fin_cases d <;> simp [Block.corner]

/-- Corner coordinates as planar points, at the level of sphere points. -/
private theorem sphereCorner_plane (B : Block) (i : Fin 4) (a : Corner) :
    B.sphereCorner i.castSucc a = inverseStereo
      (plane (if a 0 then B.upper i 0 else B.lower i 0)
        (if a 1 then B.upper i 1 else B.lower i 1)) := by
  simp only [Block.sphereCorner, Fin.lastCases_castSucc, corner_plane]

/-- Weighted distance of a convex combination: the errors are averaged. -/
private theorem convex_comb_dist {U' V' U V : E3} {lam e₁ e₂ : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (h1 : ‖U - U'‖ ≤ e₁) (h2 : ‖V - V'‖ ≤ e₂) :
    ‖((1 - lam) • U + lam • V) - ((1 - lam) • U' + lam • V')‖ ≤ max e₁ e₂ := by
  have hexp : ((1 - lam) • U + lam • V) - ((1 - lam) • U' + lam • V') =
      (1 - lam) • (U - U') + lam • (V - V') := by module
  have hle : (1 - lam) * ‖U - U'‖ + lam * ‖V - V'‖ ≤ (1 - lam) * e₁ + lam * e₂ :=
    add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith)) (mul_le_mul_of_nonneg_left h2 hl0)
  rw [hexp]
  calc ‖(1 - lam) • (U - U') + lam • (V - V')‖ ≤ ‖(1 - lam) • (U - U')‖ + ‖lam • (V - V')‖ :=
        norm_add_le _ _
    _ = (1 - lam) * ‖U - U'‖ + lam * ‖V - V'‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
          abs_of_nonneg hl0]
    _ ≤ (1 - lam) * e₁ + lam * e₂ := hle
    _ ≤ max e₁ e₂ := by
        nlinarith [mul_le_mul_of_nonneg_left (le_max_left e₁ e₂) (show 0 ≤ 1 - lam by linarith),
          mul_le_mul_of_nonneg_left (le_max_right e₁ e₂) hl0]

/-- Weights of the two-step convex combination of a square. -/
private def squareWeights (lam mu nu : ℝ) : Corner → ℝ := fun a =>
  if a 0 then (if a 1 then lam * nu else (1 - lam) * mu)
  else (if a 1 then lam * (1 - nu) else (1 - lam) * (1 - mu))

private theorem squareWeights_convex {lam mu nu : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hm0 : 0 ≤ mu)
    (hm1 : mu ≤ 1) (hn0 : 0 ≤ nu) (hn1 : nu ≤ 1) : ConvexWeights (squareWeights lam mu nu) := by
  refine ⟨?_, ?_⟩
  · intro a
    rcases h0 : a 0 <;> rcases h1 : a 1 <;>
      simp only [squareWeights, h0, h1, Bool.false_eq_true, ite_false, ite_true] <;> nlinarith
  · rw [corner_sum]
    simp only [squareWeights, Matrix.cons_val_zero, Matrix.cons_val_one, Bool.false_eq_true,
      ite_false, ite_true]
    ring

private theorem weightedCorner_square {C : Bool → Bool → E3} (lam mu nu : ℝ) :
    ∑ a, squareWeights lam mu nu a • C (a 0) (a 1) =
      (1 - lam) • ((1 - mu) • C false false + mu • C true false) +
        lam • ((1 - nu) • C false true + nu • C true true) := by
  rw [corner_sum]
  simp only [squareWeights, Matrix.cons_val_zero, Matrix.cons_val_one, Bool.false_eq_true,
    ite_false, ite_true]
  module

/-- **Two-step convex combination for a square component.** -/
private theorem square_hull {l₀ u₀ l₁ u₁ c t : ℝ} (hlc : l₀ ≤ c) (hcu : c ≤ u₀) (hlt : l₁ ≤ t)
    (htu : t ≤ u₁) (hs0 : 0 ≤ l₀ * u₀) (hs1 : 0 ≤ l₁ * u₁)
    (hb1 : l₁ ^ 2 ≤ 3) (hu1 : u₁ ^ 2 ≤ 3) (hc : c ^ 2 ≤ 3) :
    ∃ w : Corner → ℝ, ConvexWeights w ∧
      ‖(inverseStereo (plane c t) : E3) -
        ∑ a, w a • (inverseStereo (plane (if a 0 then u₀ else l₀) (if a 1 then u₁ else l₁)) : E3)‖ ≤
        max (chiSq 1 (chordSq (inverseStereo (plane l₀ l₁)) (inverseStereo (plane u₀ l₁))))
          (chiSq 1 (chordSq (inverseStereo (plane l₀ u₁)) (inverseStereo (plane u₀ u₁)))) +
        max (chiSq 1 (chordSq (inverseStereo (plane l₀ l₁)) (inverseStereo (plane l₀ u₁))))
          (chiSq 1 (chordSq (inverseStereo (plane u₀ l₁)) (inverseStereo (plane u₀ u₁)))) := by
  have hpos : (0:ℝ) < 1 + c ^ 2 := by positivity
  -- vertical chord through the point
  obtain ⟨lam, hl0, hl1, hV⟩ := exists_chord_approx_v c l₁ t u₁ hlt htu hs1
  have hV' : ‖(inverseStereo (plane c t) : E3) -
      ((1 - lam) • (inverseStereo (plane c l₁) : E3) + lam • (inverseStereo (plane c u₁) : E3))‖ ≤
      chiSq 1 (chordSq (inverseStereo (plane c l₁)) (inverseStereo (plane c u₁))) :=
    hV.trans (sliceChi_le hpos (by nlinarith) (chordSq_nonneg _ _))
  have hCV : chordSq (inverseStereo (plane c l₁)) (inverseStereo (plane c u₁)) ≤
      max (chordSq (inverseStereo (plane l₀ l₁)) (inverseStereo (plane l₀ u₁)))
        (chordSq (inverseStereo (plane u₀ l₁)) (inverseStereo (plane u₀ u₁))) :=
    chordSq_vertical_le hlc hcu hs0
  have hV'' : ‖(inverseStereo (plane c t) : E3) -
      ((1 - lam) • (inverseStereo (plane c l₁) : E3) + lam • (inverseStereo (plane c u₁) : E3))‖ ≤
      max (chiSq 1 (chordSq (inverseStereo (plane l₀ l₁)) (inverseStereo (plane l₀ u₁))))
        (chiSq 1 (chordSq (inverseStereo (plane u₀ l₁)) (inverseStereo (plane u₀ u₁)))) := by
    refine hV'.trans ((chiSq_mono hCV (chordSq_nonneg _ _)).trans ?_)
    rw [chiSq_max (chordSq_nonneg _ _) (chordSq_nonneg _ _)]
  -- horizontal chords along the two edges
  obtain ⟨mu, hm0, hm1, hU⟩ := exists_chord_approx_h l₁ l₀ c u₀ hlc hcu hs0
  have hU' : ‖(inverseStereo (plane c l₁) : E3) -
      ((1 - mu) • (inverseStereo (plane l₀ l₁) : E3) + mu • (inverseStereo (plane u₀ l₁) : E3))‖ ≤
      chiSq 1 (chordSq (inverseStereo (plane l₀ l₁)) (inverseStereo (plane u₀ l₁))) :=
    hU.trans (sliceChi_le (by positivity) (by nlinarith) (chordSq_nonneg _ _))
  obtain ⟨nu, hn0, hn1, hV2⟩ := exists_chord_approx_h u₁ l₀ c u₀ hlc hcu hs0
  have hV2' : ‖(inverseStereo (plane c u₁) : E3) -
      ((1 - nu) • (inverseStereo (plane l₀ u₁) : E3) + nu • (inverseStereo (plane u₀ u₁) : E3))‖ ≤
      chiSq 1 (chordSq (inverseStereo (plane l₀ u₁)) (inverseStereo (plane u₀ u₁))) :=
    hV2.trans (sliceChi_le (by positivity) (by nlinarith) (chordSq_nonneg _ _))
  -- combine
  refine ⟨squareWeights lam mu nu, squareWeights_convex hl0 hl1 hm0 hm1 hn0 hn1, ?_⟩
  rw [weightedCorner_square (C := fun (b₀ b₁ : Bool) =>
    (inverseStereo (plane (if b₀ then u₀ else l₀) (if b₁ then u₁ else l₁)) : E3))]
  have htri : ∀ a b c : E3, ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := fun a b c => by
    simpa only [dist_eq_norm] using dist_triangle a b c
  simp only [Bool.false_eq_true, ite_false, ite_true]
  refine le_trans (htri _ ((1 - lam) • (inverseStereo (plane c l₁) : E3) +
    lam • (inverseStereo (plane c u₁) : E3)) _) ?_
  have hstep2 := convex_comb_dist hl0 hl1 hU' hV2'
  have hle1 := le_max_left (chiSq 1 (chordSq (inverseStereo (plane l₀ l₁))
      (inverseStereo (plane l₀ u₁)))) (chiSq 1 (chordSq (inverseStereo (plane u₀ l₁))
      (inverseStereo (plane u₀ u₁))))
  have hle2 := le_max_right (chiSq 1 (chordSq (inverseStereo (plane l₀ l₁))
      (inverseStereo (plane l₀ u₁)))) (chiSq 1 (chordSq (inverseStereo (plane u₀ l₁))
      (inverseStereo (plane u₀ u₁))))
  have hle3 := le_max_left (chiSq 1 (chordSq (inverseStereo (plane l₀ l₁))
      (inverseStereo (plane u₀ l₁)))) (chiSq 1 (chordSq (inverseStereo (plane l₀ u₁))
      (inverseStereo (plane u₀ u₁))))
  have hle4 := le_max_right (chiSq 1 (chordSq (inverseStereo (plane l₀ l₁))
      (inverseStereo (plane u₀ l₁)))) (chiSq 1 (chordSq (inverseStereo (plane l₀ u₁))
      (inverseStereo (plane u₀ u₁))))
  linarith

/-- **One-step convex combination for the segment on the axis.** -/
private theorem segment_hull {l₀ u₀ c : ℝ} (hlc : l₀ ≤ c) (hcu : c ≤ u₀) (hlu : 0 ≤ l₀ * u₀) :
    ∃ w : Corner → ℝ, ConvexWeights w ∧
      ‖(inverseStereo (plane c 0) : E3) -
        ∑ a, w a • (inverseStereo (plane (if a 0 then u₀ else l₀) 0) : E3)‖ ≤
        chiSq 2 (chordSq (inverseStereo (plane l₀ 0)) (inverseStereo (plane u₀ 0))) := by
  obtain ⟨lam, hl0, hl1, h⟩ := exists_chord_approx_h 0 l₀ c u₀ hlc hcu hlu
  have h' : ‖(inverseStereo (plane c 0) : E3) -
      ((1 - lam) • (inverseStereo (plane l₀ 0) : E3) + lam • (inverseStereo (plane u₀ 0) : E3))‖ ≤
      chiSq 2 (chordSq (inverseStereo (plane l₀ 0)) (inverseStereo (plane u₀ 0))) := by
    (convert h using 1; norm_num)
  refine ⟨fun a => (if a 0 then lam else 1 - lam) / 2, ⟨?_, ?_⟩, ?_⟩
  · intro a
    rcases ha : a 0 <;> simp only [ha, Bool.false_eq_true, ite_false, ite_true] <;>
      nlinarith
  · rw [corner_sum]
    simp only [Matrix.cons_val_zero, Bool.false_eq_true, ite_false, ite_true]
    ring
  · rw [corner_sum]
    simp only [Matrix.cons_val_zero, Bool.false_eq_true, ite_false, ite_true]
    have heq : ((1 - lam) / 2 : ℝ) • (inverseStereo (plane l₀ 0) : E3) +
        ((1 - lam) / 2 : ℝ) • (inverseStereo (plane l₀ 0) : E3) +
        (lam / 2 : ℝ) • (inverseStereo (plane u₀ 0) : E3) +
        (lam / 2 : ℝ) • (inverseStereo (plane u₀ 0) : E3) =
        (1 - lam) • (inverseStereo (plane l₀ 0) : E3) +
          lam • (inverseStereo (plane u₀ 0) : E3) := by module
    rw [heq]
    exact h'

/-- The diameter of the first component is the chord between its two endpoints. -/
private theorem diameterSq_zero (B : Block) (hl1 : B.lower 0 1 = 0) (hu1 : B.upper 0 1 = 0) :
    B.diameterSq (Fin.castSucc 0) = chordSq (inverseStereo (plane (B.lower 0 0) 0))
      (inverseStereo (plane (B.upper 0 0) 0)) := by
  have hc : ∀ a : Corner, B.sphereCorner (Fin.castSucc 0) a =
      inverseStereo (plane (if a 0 then B.upper 0 0 else B.lower 0 0) 0) := by
    intro a
    have h := sphereCorner_plane B 0 a
    rw [hl1, hu1] at h
    simp only [ite_self] at h
    exact h
  unfold Block.diameterSq maxOver
  apply le_antisymm
  · apply (Finset.sup'_le_iff Finset.univ_nonempty (fun p : Corner × Corner =>
      chordSq (B.sphereCorner (Fin.castSucc 0) p.1) (B.sphereCorner (Fin.castSucc 0) p.2))).mpr
    rintro ⟨a, b⟩ -
    rw [hc a, hc b]
    rcases ha : a 0 <;> rcases hb : b 0 <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, chordSq_self, chordSq_comm] <;>
      solve
      | exact le_rfl
      | exact chordSq_nonneg _ _
  · have h := Finset.le_sup'
        (f := fun p : Corner × Corner =>
          chordSq (B.sphereCorner (Fin.castSucc 0) p.1) (B.sphereCorner (Fin.castSucc 0) p.2))
        (Finset.mem_univ ((![true, false], ![false, false]) : Corner × Corner))
    rw [hc ![true, false], hc ![false, false]] at h
    simp only [Matrix.cons_val_zero, Bool.false_eq_true, ite_false,
      ite_true] at h
    rw [chordSq_comm] at h
    exact h

/-- **G5-1: the distance from any sphere point of a component to its vertex hull is at most
`B.delta i`.** -/
theorem proof : FivePointEnergy.TaskStatements.G5.G5_1 := by
  intro B hB i
  obtain ⟨hle, h0, hl1, hu1, hsq, hb⟩ := hB
  induction i using Fin.lastCases with
  | last =>
    -- the north pole: unit weights, zero error
    intro v hv
    rw [InComponent, Fin.lastCases_last] at hv
    subst hv
    have hd : Block.delta B (Fin.last 4) = 0 := by simp [Block.delta]
    have hcorner : ∀ a : Corner, (B.sphereCorner (Fin.last 4) a : E3) = ((northPole : E3)) := by
      intro a; rfl
    refine ⟨fun _ => (1:ℝ)/4, ⟨fun a => by norm_num, by rw [corner_sum]; norm_num⟩, ?_⟩
    rw [hd]
    show ‖((northPole : UnitSphere) : E3) -
      weightedCorner B (Fin.last 4) (fun _ => (1:ℝ)/4)‖ ≤ 0
    simp only [weightedCorner, hcorner]
    have heq : ((1:ℝ)/4) • ((northPole : E3)) + ((1:ℝ)/4) • ((northPole : E3)) +
        ((1:ℝ)/4) • ((northPole : E3)) + ((1:ℝ)/4) • ((northPole : E3)) = ((northPole : E3)) := by
      module
    rw [corner_sum, heq]
    simp
  | cast j =>
    induction j using Fin.cases with
    | zero =>
      -- the first component: a segment on the axis
      intro v hv
      rw [InComponent, Fin.lastCases_castSucc] at hv
      obtain ⟨q, hq, hvq⟩ := hv
      obtain ⟨hlq0, huq0⟩ := hq 0
      obtain ⟨hlq1, huq1⟩ := hq 1
      have hq1 : q 1 = 0 := by linarith
      have hqp : q = plane (q 0) 0 := by
        ext d
        fin_cases d
        · rfl
        · exact hq1
      have hq' : inverseStereo (plane (q 0) 0) = v := by
        rw [← hvq]; exact (congrArg inverseStereo hqp).symm
      have hlu : 0 ≤ B.lower 0 0 * B.upper 0 0 := by
        nlinarith [mul_nonneg h0 (sub_nonneg.mpr (hle 0 0))]
      obtain ⟨w, hw, hdist⟩ := segment_hull (l₀ := B.lower 0 0) (u₀ := B.upper 0 0) (c := q 0)
        hlq0 huq0 hlu
      refine ⟨w, hw, ?_⟩
      rw [delta_zero, diameterSq_zero B hl1 hu1]
      have hsum : weightedCorner B (Fin.castSucc 0) w = ∑ a, w a •
          (inverseStereo (plane (if a 0 then B.upper 0 0 else B.lower 0 0) 0) : E3) := by
        simp only [weightedCorner, sphereCorner_plane, hl1, hu1, ite_self]
      rw [hsum, ← hq']
      exact hdist
    | succ j =>
      -- a square component: vertical chord, then the two horizontal edges
      intro v hv
      rw [InComponent, Fin.lastCases_castSucc] at hv
      obtain ⟨q, hq, hvq⟩ := hv
      have hqp : q = plane (q 0) (q 1) := by ext d; fin_cases d <;> rfl
      have hq' : inverseStereo (plane (q 0) (q 1)) = v := by
        rw [← hvq]; exact (congrArg inverseStereo hqp).symm
      obtain ⟨hlq0, huq0⟩ := hq 0
      obtain ⟨hlq1, huq1⟩ := hq 1
      have hsq0 := hb j 0
      have hsq1 := hb j 1
      obtain ⟨w, hw, hdist⟩ := square_hull (l₀ := B.lower j.succ 0) (u₀ := B.upper j.succ 0)
        (l₁ := B.lower j.succ 1) (u₁ := B.upper j.succ 1) (c := q 0) (t := q 1)
        hlq0 huq0 hlq1 huq1 hsq0.2.2 hsq1.2.2
        (sq_le_three_of_abs_le hsq1.1 ((hle j.succ 1).trans hsq1.2.1))
        (sq_le_three_of_abs_le (hsq1.1.trans (hle j.succ 1)) hsq1.2.1)
        (sq_le_three_of_abs_le (hsq0.1.trans hlq0) (huq0.trans hsq0.2.1))
      refine ⟨w, hw, ?_⟩
      rw [delta_sq B j]
      simp only [sphereCorner_plane]
      rw [← hq']
      have hsum : weightedCorner B j.succ.castSucc w = ∑ a, w a •
          (inverseStereo (plane (if a 0 then B.upper j.succ 0 else B.lower j.succ 0)
            (if a 1 then B.upper j.succ 1 else B.lower j.succ 1)) : E3) := by
        simp only [weightedCorner, sphereCorner_plane]
      rw [hsum]
      exact hdist

end FivePointEnergy.Tasks.G5.Task_G5_1

-- Local axiom audit (the project's `verify_task.py` repeats this on the delivered module).
#print axioms FivePointEnergy.Tasks.G5.Task_G5_1.proof
