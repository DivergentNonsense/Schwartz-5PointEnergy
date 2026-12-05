module

public import FivePointEnergy.TaskStatements.G3
public import FivePointEnergy.Tasks.G3.Task_G3_1
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # G3-2: the two triples of B2 and the joint equality (Schwartz v4, Lemmas 6.3, 6.6–6.7)

Delivery for `FivePointEnergy.Tasks.G3.Task_G3_2.proof`, target path
`FivePointEnergy/Tasks/G3/Task_G3_2.lean`.

Write `u = s/2 ≥ 1`. For planar points `a, b` the triple of chords `ab`, `aN`, `bN` has energy
`tri u A B D = (AB/(4D))^u + (A/4)^u + (B/4)^u` with `A = 1 + |a|²`, `B = 1 + |b|²` and
`D = |a − b|²` (`tripleEnergy_eq`).

* Centering (B21). With midpoint `c` and half difference `d`, `|d| ≤ 1`, the centered pair `±d`
  has `tri u M M D` with `M = 1 + |d|²`. The identity
  `AB − M² = |c|²(2 − 2|d|²) + |c|⁴ + 4(c₀d₁ − c₁d₀)²` and `A + B − 2M = 2|c|²`, with the tangent
  lines of `t ↦ t^u` (Bernoulli), give `tri u M M D ≤ tri u A B D`, strictly when `c ≠ 0`
  (`center_facts`, `tri_le`, `tri_lt`).
* Shrinking (B22). The centered triple at half-chord `r` is
  `triR u r = U^u + 2V^u` with `U = (1 + r²)²/(16r²)`, `V = (1 + r²)/4`. For `1/√3 ≤ r₁ < r₂`
  the tangent lines and `U₁ ≤ V₁` reduce `triR u r₁ < triR u r₂` to
  `2(V₂ − V₁) − (U₁ − U₂) = (r₂ − r₁)(r₁ + r₂)(9r₁²r₂² − 1)/(16r₁²r₂²) > 0` (`triR_lt`).
* `symmetrize p` centers the pair `p₀, p₂` at half-chord `|v|/2 < 1`, and centers the pair
  `p₁, p₃` at half-length `|w|/2 < 1` before shrinking it to `|w⊥|/2 ≥ 348/512 > 1/√3`.
* Joint equality forces both centers to vanish and `v ⊥ w`, which together with the sign
  conditions of `upsilon` give `p = symmetrize p`.
-/

@[expose] public section

noncomputable section

namespace FivePointEnergy.Tasks.G3.Task_G3_2

open FivePointEnergy.TaskStatements.G3 FivePointEnergy.Contracts Real
open scoped InnerProductSpace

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

/-- The triple energy `(AB/(4D))^u + (A/4)^u + (B/4)^u`. -/
def tri (u A B D : ℝ) : ℝ := (A * B / (4 * D)) ^ u + (A / 4) ^ u + (B / 4) ^ u

/-- Centering lowers the triple: `M² ≤ AB` and `2M ≤ A + B`. -/
theorem tri_le {u A B M D : ℝ} (hu : 1 ≤ u) (hM : 0 < M) (hD : 0 < D) (hA : 0 < A)
    (hB : 0 < B) (hAB : M ^ 2 ≤ A * B) (hsum : 2 * M ≤ A + B) :
    tri u M M D ≤ tri u A B D := by
  unfold tri
  have h1 : (M * M / (4 * D)) ^ u ≤ (A * B / (4 * D)) ^ u := by
    apply rpow_le_rpow (by positivity) _ (by linarith)
    rw [← sq]
    gcongr
  obtain ⟨m, hm⟩ : ∃ m, m = (A + B) / 8 := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; positivity
  have tA := rpow_tangent hu hm0 (by positivity : (0 : ℝ) ≤ A / 4)
  have tB := rpow_tangent hu hm0 (by positivity : (0 : ℝ) ≤ B / 4)
  have hzero : u * m ^ (u - 1) * (A / 4 - m) + u * m ^ (u - 1) * (B / 4 - m) = 0 := by
    rw [hm]
    ring
  have hMm : (M / 4) ^ u ≤ m ^ u :=
    rpow_le_rpow (by positivity) (by rw [hm]; linarith) (by linarith)
  linarith

/-- Strict centering when `M² < AB`. -/
theorem tri_lt {u A B M D : ℝ} (hu : 1 ≤ u) (hM : 0 < M) (hD : 0 < D) (hA : 0 < A)
    (hB : 0 < B) (hAB : M ^ 2 < A * B) (hsum : 2 * M ≤ A + B) :
    tri u M M D < tri u A B D := by
  have hle := tri_le hu hM hD hA hB hAB.le hsum
  unfold tri at hle ⊢
  have h1 : (M * M / (4 * D)) ^ u < (A * B / (4 * D)) ^ u := by
    apply rpow_lt_rpow (by positivity) _ (by linarith)
    rw [← sq]
    gcongr
  have h1' : (M * M / (4 * D)) ^ u ≤ (A * B / (4 * D)) ^ u := h1.le
  -- the two north-pole terms already compare as in `tri_le`
  obtain ⟨m, hm⟩ : ∃ m, m = (A + B) / 8 := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; positivity
  have tA := rpow_tangent hu hm0 (by positivity : (0 : ℝ) ≤ A / 4)
  have tB := rpow_tangent hu hm0 (by positivity : (0 : ℝ) ≤ B / 4)
  have hzero : u * m ^ (u - 1) * (A / 4 - m) + u * m ^ (u - 1) * (B / 4 - m) = 0 := by
    rw [hm]
    ring
  have hMm : (M / 4) ^ u ≤ m ^ u :=
    rpow_le_rpow (by positivity) (by rw [hm]; linarith) (by linarith)
  linarith

/-- The centered triple at half-chord `r`. -/
def triR (u r : ℝ) : ℝ := tri u (1 + r ^ 2) (1 + r ^ 2) (4 * r ^ 2)

/-- Shrinking: `triR u` is strictly increasing on `[1/√3, ∞)`. -/
theorem triR_lt {u r1 r2 : ℝ} (hu : 1 ≤ u) (hr1 : 0 < r1) (h3 : 1 ≤ 3 * r1 ^ 2)
    (h12 : r1 < r2) : triR u r1 < triR u r2 := by
  have hr2 : 0 < r2 := hr1.trans h12
  unfold triR tri
  obtain ⟨U1, hU1⟩ : ∃ U, U = (1 + r1 ^ 2) * (1 + r1 ^ 2) / (4 * (4 * r1 ^ 2)) := ⟨_, rfl⟩
  obtain ⟨U2, hU2⟩ : ∃ U, U = (1 + r2 ^ 2) * (1 + r2 ^ 2) / (4 * (4 * r2 ^ 2)) := ⟨_, rfl⟩
  obtain ⟨V1, hV1⟩ : ∃ V, V = (1 + r1 ^ 2) / 4 := ⟨_, rfl⟩
  obtain ⟨V2, hV2⟩ : ∃ V, V = (1 + r2 ^ 2) / 4 := ⟨_, rfl⟩
  rw [← hU1, ← hU2, ← hV1, ← hV2]
  have hU1p : 0 < U1 := by rw [hU1]; positivity
  have hU2p : 0 < U2 := by rw [hU2]; positivity
  have hV1p : 0 < V1 := by rw [hV1]; positivity
  have hV2p : 0 < V2 := by rw [hV2]; positivity
  have hV12 : V1 < V2 := by
    rw [hV1, hV2]
    nlinarith
  have hUV : U1 ≤ V1 := by
    rw [hU1, hV1, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hpoly : 0 < (U2 - U1) + 2 * (V2 - V1) := by
    have key : (U2 - U1) + 2 * (V2 - V1) =
        (r2 - r1) * (r1 + r2) * (9 * r1 ^ 2 * r2 ^ 2 - 1) / (16 * r1 ^ 2 * r2 ^ 2) := by
      rw [hU1, hU2, hV1, hV2]
      field_simp
      ring
    rw [key]
    have h9 : 0 < 9 * r1 ^ 2 * r2 ^ 2 - 1 := by nlinarith
    have hd : 0 < r2 - r1 := by linarith
    positivity
  have tU := rpow_tangent hu hU1p hU2p.le
  have tV := rpow_tangent hu hV1p hV2p.le
  have hupos : 0 < u := by linarith
  have hV1pow : 0 < V1 ^ (u - 1) := rpow_pos_of_pos hV1p _
  rcases le_or_gt U1 U2 with h | h
  · have e1 : 0 ≤ u * U1 ^ (u - 1) * (U2 - U1) := by
      have := rpow_pos_of_pos hU1p (u - 1)
      have : 0 ≤ U2 - U1 := by linarith
      positivity
    have e2 : 0 < u * V1 ^ (u - 1) * (V2 - V1) := by
      have : 0 < V2 - V1 := by linarith
      positivity
    linarith
  · have hpow : U1 ^ (u - 1) ≤ V1 ^ (u - 1) := rpow_le_rpow hU1p.le hUV (by linarith)
    have e1 : u * V1 ^ (u - 1) * (U2 - U1) ≤ u * U1 ^ (u - 1) * (U2 - U1) := by
      have : U2 - U1 < 0 := by linarith
      have : 0 ≤ u * (V1 ^ (u - 1) - U1 ^ (u - 1)) := by
        have := sub_nonneg.2 hpow
        positivity
      nlinarith
    have e2 : 0 < u * V1 ^ (u - 1) * ((U2 - U1) + 2 * (V2 - V1)) := by positivity
    nlinarith

/-! ### Triples of the avatar -/

theorem riesz_eq {s x : ℝ} (hs : 0 < s) (hx : 0 < x) : riesz s x = x⁻¹ ^ (s / 2) := by
  simp only [riesz, hs, ↓reduceIte]
  rw [show -s / 2 = -(s / 2) by ring, rpow_neg hx.le, inv_rpow hx.le]

theorem avatar_zero (p : Parameters) : avatar p 0 = inverseStereo (p 0) := avatar_castSucc p 0

theorem avatar_one (p : Parameters) : avatar p 1 = inverseStereo (p 1) := avatar_castSucc p 1

theorem avatar_two (p : Parameters) : avatar p 2 = inverseStereo (p 2) := avatar_castSucc p 2

theorem avatar_three (p : Parameters) : avatar p 3 = inverseStereo (p 3) := avatar_castSucc p 3

theorem avatar_four (p : Parameters) : avatar p 4 = northPole := avatar_last p

/-- The triple of two planar points and the north pole. -/
theorem tripleEnergy_eq {s : ℝ} (hs : 0 < s) {p : Parameters} {i j : Fin 5} {a b : Plane}
    (ha : avatar p i = inverseStereo a) (hb : avatar p j = inverseStereo b)
    (hab : 0 < dist a b) :
    tripleEnergy s p i j = tri (s / 2) (1 + ‖a‖ ^ 2) (1 + ‖b‖ ^ 2) (dist a b ^ 2) := by
  simp only [tripleEnergy, pairEnergy, ha, hb, avatar_four]
  rw [chordSq_inverseStereo, chordSq_inverseStereo_northPole, chordSq_inverseStereo_northPole]
  have hA : 0 < 1 + ‖a‖ ^ 2 := by positivity
  have hB : 0 < 1 + ‖b‖ ^ 2 := by positivity
  have hD : 0 < dist a b ^ 2 := pow_pos hab 2
  rw [riesz_eq hs (by positivity), riesz_eq hs (by positivity), riesz_eq hs (by positivity),
    inv_div, inv_div, inv_div]
  rfl

/-- The midpoint identity behind the centering step. -/
theorem center_facts (a b : Plane) (hd : dist a b ^ 2 ≤ 4) :
    (1 + dist a b ^ 2 / 4) ^ 2 ≤ (1 + ‖a‖ ^ 2) * (1 + ‖b‖ ^ 2) ∧
    2 * (1 + dist a b ^ 2 / 4) ≤ (1 + ‖a‖ ^ 2) + (1 + ‖b‖ ^ 2) ∧
    ((1 + dist a b ^ 2 / 4) ^ 2 = (1 + ‖a‖ ^ 2) * (1 + ‖b‖ ^ 2) →
      a 0 + b 0 = 0 ∧ a 1 + b 1 = 0) := by
  rw [dist_eq_norm, plane_sub_norm_sq] at hd ⊢
  rw [plane_norm_sq, plane_norm_sq]
  have key : (1 + (a 0 ^ 2 + a 1 ^ 2)) * (1 + (b 0 ^ 2 + b 1 ^ 2)) -
      (1 + ((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2) / 4) ^ 2 =
      (((a 0 + b 0) / 2) ^ 2 + ((a 1 + b 1) / 2) ^ 2) *
          (2 - 2 * (((a 0 - b 0) / 2) ^ 2 + ((a 1 - b 1) / 2) ^ 2)) +
        (((a 0 + b 0) / 2) ^ 2 + ((a 1 + b 1) / 2) ^ 2) ^ 2 +
        4 * ((a 0 + b 0) / 2 * ((a 1 - b 1) / 2) - (a 1 + b 1) / 2 * ((a 0 - b 0) / 2)) ^ 2 := by
    ring
  have hdd : 0 ≤ 2 - 2 * (((a 0 - b 0) / 2) ^ 2 + ((a 1 - b 1) / 2) ^ 2) := by nlinarith
  have hcc : 0 ≤ ((a 0 + b 0) / 2) ^ 2 + ((a 1 + b 1) / 2) ^ 2 := by positivity
  refine ⟨?_, by nlinarith [sq_nonneg (a 0 + b 0), sq_nonneg (a 1 + b 1)], fun h => ?_⟩
  · nlinarith [mul_nonneg hcc hdd, sq_nonneg (((a 0 + b 0) / 2) ^ 2 + ((a 1 + b 1) / 2) ^ 2),
      sq_nonneg ((a 0 + b 0) / 2 * ((a 1 - b 1) / 2) - (a 1 + b 1) / 2 * ((a 0 - b 0) / 2))]
  · have h4 : (((a 0 + b 0) / 2) ^ 2 + ((a 1 + b 1) / 2) ^ 2) ^ 2 ≤ 0 := by
      nlinarith [mul_nonneg hcc hdd,
        sq_nonneg ((a 0 + b 0) / 2 * ((a 1 - b 1) / 2) - (a 1 + b 1) / 2 * ((a 0 - b 0) / 2))]
    have h0 : ((a 0 + b 0) / 2) ^ 2 + ((a 1 + b 1) / 2) ^ 2 = 0 := by nlinarith
    have hc := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h0
    have e0 := (pow_eq_zero_iff two_ne_zero).mp hc.1
    have e1 := (pow_eq_zero_iff two_ne_zero).mp hc.2
    constructor <;> linarith

/-- Centering a pair lowers its triple, strictly unless the midpoint is the origin. -/
theorem center_le {u : ℝ} (hu : 1 ≤ u) {a b : Plane} (hab : 0 < dist a b)
    (hd : dist a b ^ 2 ≤ 4) :
    triR u (dist a b / 2) ≤ tri u (1 + ‖a‖ ^ 2) (1 + ‖b‖ ^ 2) (dist a b ^ 2) ∧
    (triR u (dist a b / 2) = tri u (1 + ‖a‖ ^ 2) (1 + ‖b‖ ^ 2) (dist a b ^ 2) →
      a 0 + b 0 = 0 ∧ a 1 + b 1 = 0) := by
  obtain ⟨h1, h2, h3⟩ := center_facts a b hd
  have htr : triR u (dist a b / 2) =
      tri u (1 + dist a b ^ 2 / 4) (1 + dist a b ^ 2 / 4) (dist a b ^ 2) := by
    unfold triR
    ring_nf
  rw [htr]
  have hM : 0 < 1 + dist a b ^ 2 / 4 := by positivity
  have hD : 0 < dist a b ^ 2 := pow_pos hab 2
  have hA : 0 < 1 + ‖a‖ ^ 2 := by positivity
  have hB : 0 < 1 + ‖b‖ ^ 2 := by positivity
  refine ⟨tri_le hu hM hD hA hB h1 h2, fun heq => h3 ?_⟩
  rcases h1.lt_or_eq with hlt | heq'
  · exact absurd heq (tri_lt hu hM hD hA hB hlt h2).ne
  · exact heq'

/-- The component of `w` perpendicular to `v`. -/
theorem perp_norm_sq {v w : Plane} (hv : 0 < ‖v‖) :
    ‖w - (⟪v, w⟫_ℝ / ‖v‖ ^ 2) • v‖ ^ 2 = ‖w‖ ^ 2 - ⟪v, w⟫_ℝ ^ 2 / ‖v‖ ^ 2 := by
  rw [@norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_comm w v]
  field_simp
  ring

theorem perp_le {v w : Plane} (hv : 0 < ‖v‖) :
    ‖w - (⟪v, w⟫_ℝ / ‖v‖ ^ 2) • v‖ ≤ ‖w‖ ∧
      (‖w - (⟪v, w⟫_ℝ / ‖v‖ ^ 2) • v‖ = ‖w‖ → ⟪v, w⟫_ℝ = 0) := by
  have h := perp_norm_sq (w := w) hv
  have hq : 0 ≤ ⟪v, w⟫_ℝ ^ 2 / ‖v‖ ^ 2 := by positivity
  refine ⟨?_, fun heq => ?_⟩
  · exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (by linarith)
  · rw [heq] at h
    have h0 : ⟪v, w⟫_ℝ ^ 2 / ‖v‖ ^ 2 = 0 := by linarith
    have hv2 : 0 < ‖v‖ ^ 2 := by positivity
    rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · exact pow_eq_zero_iff (two_ne_zero) |>.mp h0
    · exact absurd h0 hv2.ne'

/-- The two triples of an axis-symmetric configuration. -/
theorem triple_axis {s x y : ℝ} (hs : 0 < s) (hx : 0 < x) (hy : 0 < y) :
    tripleEnergy s (axisParameters x y) 0 2 = triR (s / 2) x ∧
      tripleEnergy s (axisParameters x y) 1 3 = triR (s / 2) y := by
  have h0 : avatar (axisParameters x y) 0 = inverseStereo (plane x 0) := by
    rw [avatar_zero]
    simp [axisParameters]
  have h1 : avatar (axisParameters x y) 1 = inverseStereo (plane 0 (-y)) := by
    rw [avatar_one]
    simp [axisParameters]
  have h2 : avatar (axisParameters x y) 2 = inverseStereo (plane (-x) 0) := by
    rw [avatar_two]
    simp [axisParameters]
  have h3 : avatar (axisParameters x y) 3 = inverseStereo (plane 0 y) := by
    rw [avatar_three]
    simp [axisParameters]
  constructor
  · rw [tripleEnergy_eq hs h0 h2]
    · rw [dist_eq_norm, plane_sub_norm_sq, plane_norm_sq, plane_norm_sq]
      simp only [plane_zero, plane_one, triR]
      ring_nf
    · rw [dist_eq_norm, ← sq_lt_sq₀ (le_refl 0) (norm_nonneg _), plane_sub_norm_sq]
      simp only [plane_zero, plane_one]
      nlinarith
  · rw [tripleEnergy_eq hs h1 h3]
    · rw [dist_eq_norm, plane_sub_norm_sq, plane_norm_sq, plane_norm_sq]
      simp only [plane_zero, plane_one, triR]
      ring_nf
    · rw [dist_eq_norm, ← sq_lt_sq₀ (le_refl 0) (norm_nonneg _), plane_sub_norm_sq]
      simp only [plane_zero, plane_one]
      nlinarith

/-! ### Coordinates in `upsilon` -/

/-- The pair `p₁, p₃` of a point of `upsilon` has positive length at most `2`. -/
theorem pair13_bounds {p : Parameters} (hp : p ∈ upsilon) :
    0 < dist (p 1) (p 3) ∧ dist (p 1) (p 3) ^ 2 ≤ 4 := by
  obtain ⟨-, -, -, -, h10a, h10b, h11a, h11b, -, -, -, -, h30a, h30b, h31a, h31b⟩ := hp
  constructor
  · rw [dist_eq_norm, ← sq_lt_sq₀ (le_refl 0) (norm_nonneg _), plane_sub_norm_sq]
    nlinarith
  · rw [dist_eq_norm, plane_sub_norm_sq]
    nlinarith

/-- The equality configuration is the axis-symmetric one. -/
theorem axis_eq_of {p : Parameters} {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h00 : 0 < p 0 0)
    (h11 : p 1 1 < 0) (h01 : p 0 1 = 0) (c0 : p 0 0 + p 2 0 = 0) (c1 : p 0 1 + p 2 1 = 0)
    (c2 : p 1 0 + p 3 0 = 0) (c3 : p 1 1 + p 3 1 = 0)
    (hinner : ⟪p 0 - p 2, p 1 - p 3⟫_ℝ = 0) (hX : ‖p 0 - p 2‖ / 2 = x)
    (hY : dist (p 1) (p 3) / 2 = y) : axisParameters x y = p := by
  have h20 : p 2 0 = -p 0 0 := by linarith
  have h21 : p 2 1 = 0 := by linarith
  have h30 : p 3 0 = -p 1 0 := by linarith
  have h31 : p 3 1 = -p 1 1 := by linarith
  rw [Task_G3_1.plane_inner] at hinner
  simp only [PiLp.sub_apply, h20, h21, h30, h01] at hinner
  have hp10 : p 1 0 = 0 := by
    have hm : p 0 0 * p 1 0 = 0 := by linear_combination hinner / 4
    exact (mul_eq_zero.mp hm).resolve_left h00.ne'
  have hxv : x = p 0 0 := by
    have hn : (2 * x) ^ 2 = (2 * p 0 0) ^ 2 := by
      rw [← hX, show 2 * (‖p 0 - p 2‖ / 2) = ‖p 0 - p 2‖ by ring, plane_sub_norm_sq, h20, h21,
        h01]
      ring
    have := (sq_eq_sq₀ (by linarith) (by linarith)).mp hn
    linarith
  have hyv : y = -p 1 1 := by
    have hn : (2 * y) ^ 2 = (-(2 * p 1 1)) ^ 2 := by
      rw [← hY, show 2 * (dist (p 1) (p 3) / 2) = dist (p 1) (p 3) by ring, dist_eq_norm,
        plane_sub_norm_sq, h30, h31, hp10]
      ring
    have := (sq_eq_sq₀ (by linarith) (by linarith)).mp hn
    linarith
  funext i
  fin_cases i
  · refine PiLp.ext fun j => ?_
    fin_cases j <;> simp [axisParameters, hxv, h01]
  · refine PiLp.ext fun j => ?_
    fin_cases j <;> simp [axisParameters, hyv, hp10]
  · refine PiLp.ext fun j => ?_
    fin_cases j <;> simp [axisParameters, hxv, h20, h21]
  · refine PiLp.ext fun j => ?_
    fin_cases j <;> simp [axisParameters, hyv, h30, h31, hp10]

/-! ### The delivery -/

/-- G3-2: B2 on both triples, with the joint equality criterion. -/
theorem proof : FivePointEnergy.TaskStatements.G3.G3_2 := by
  intro p hp s hs
  dsimp only
  have hs0 : 0 < s := by linarith
  have hu : 1 ≤ s / 2 := by linarith
  obtain ⟨hD13, hD13'⟩ := pair13_bounds hp
  obtain ⟨x, hx, y, hy, hxy⟩ := Task_G3_1.parameter_bounds hp
  simp only [Set.mem_Icc] at hx hy
  have h00 : 0 < p 0 0 := by linarith [hp.2.1]
  have h11 : p 1 1 < 0 := by linarith [hp.2.2.2.2.2.2.2.1]
  have h01 : p 0 1 = 0 := hp.2.2.2.1
  -- The radii of `symmetrize p`.
  have hsym : symmetrize p = axisParameters (‖p 0 - p 2‖ / 2)
      (‖p 1 - p 3 - (⟪p 0 - p 2, p 1 - p 3⟫_ℝ / ‖p 0 - p 2‖ ^ 2) • (p 0 - p 2)‖ / 2) := rfl
  have hX : ‖p 0 - p 2‖ / 2 = x := by
    have := congrArg (fun q : Parameters => q 0 0) (hsym.symm.trans hxy)
    simpa [axisParameters] using this
  have hY : ‖p 1 - p 3 - (⟪p 0 - p 2, p 1 - p 3⟫_ℝ / ‖p 0 - p 2‖ ^ 2) • (p 0 - p 2)‖ / 2 = y := by
    have := congrArg (fun q : Parameters => q 3 1) (hsym.symm.trans hxy)
    simpa [axisParameters] using this
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  obtain ⟨hq02, hq13⟩ := triple_axis hs0 hx0 hy0
  rw [hxy, hq02, hq13]
  -- The pair `p₀, p₂` is centered.
  have hxd : x = dist (p 0) (p 2) / 2 := by rw [dist_eq_norm]; linarith
  have hD02 : 0 < dist (p 0) (p 2) := by linarith
  have hD02' : dist (p 0) (p 2) ^ 2 ≤ 4 := by
    have h2 : dist (p 0) (p 2) ≤ 2 := by linarith
    calc dist (p 0) (p 2) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ dist_nonneg h2 2
      _ = 4 := by norm_num
  have F1 : triR (s / 2) x ≤ tripleEnergy s p 0 2 ∧
      (triR (s / 2) x = tripleEnergy s p 0 2 → p 0 0 + p 2 0 = 0 ∧ p 0 1 + p 2 1 = 0) := by
    rw [tripleEnergy_eq hs0 (avatar_zero p) (avatar_two p) hD02, hxd]
    exact center_le hu hD02 hD02'
  -- The pair `p₁, p₃` is centered and then shrunk.
  have F2 : triR (s / 2) (dist (p 1) (p 3) / 2) ≤ tripleEnergy s p 1 3 ∧
      (triR (s / 2) (dist (p 1) (p 3) / 2) = tripleEnergy s p 1 3 →
        p 1 0 + p 3 0 = 0 ∧ p 1 1 + p 3 1 = 0) := by
    rw [tripleEnergy_eq hs0 (avatar_one p) (avatar_three p) hD13]
    exact center_le hu hD13 hD13'
  have hv : 0 < ‖p 0 - p 2‖ := by linarith
  obtain ⟨hperp1, hperp2⟩ := perp_le (w := p 1 - p 3) hv
  have F3 : y ≤ dist (p 1) (p 3) / 2 := by rw [dist_eq_norm]; linarith
  have hy3 : 1 ≤ 3 * y ^ 2 := by
    have : (348 / 512 : ℝ) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) hy.1 2
    linarith
  have F4 : triR (s / 2) y ≤ triR (s / 2) (dist (p 1) (p 3) / 2) := by
    rcases F3.lt_or_eq with h | h
    · exact (triR_lt hu hy0 hy3 h).le
    · rw [h]
  refine ⟨F1.1, F4.trans F2.1, ⟨fun ⟨e1, e2⟩ => ?_, fun h => ?_⟩⟩
  · obtain ⟨c0, c1⟩ := F1.2 e1
    have hyY : y = dist (p 1) (p 3) / 2 := by
      rcases F3.lt_or_eq with h | h
      · have := (triR_lt hu hy0 hy3 h).trans_le F2.1
        linarith
      · exact h
    rw [hyY] at e2
    obtain ⟨c2, c3⟩ := F2.2 e2
    have hinner : ⟪p 0 - p 2, p 1 - p 3⟫_ℝ = 0 :=
      hperp2 (by rw [dist_eq_norm] at hyY; linarith)
    exact axis_eq_of hx0 hy0 h00 h11 h01 c0 c1 c2 c3 hinner hX hyY.symm
  · rw [← h, hq02, hq13]
    exact ⟨rfl, rfl⟩

end FivePointEnergy.Tasks.G3.Task_G3_2
