module

public import FivePointEnergy.TaskStatements.G1
import SphericalGeometry.Foundation.Orthogonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # G1-8: Tumanov Proposition 5.1, the reduction to a reflected pair

Delivery for `FivePointEnergy.Tasks.G1.Task_G1_8.proof`, target path
`FivePointEnergy/Tasks/G1/Task_G1_8.lean`, following Tumanov v2 Proposition 5.1.

Let `X` be valid with diagonal equilibrium `(αᵢ − λₖ) xᵢₖ = cₖ`, columns
`∑ᵢ xᵢₖ xᵢₗ = δₖₗ λₖ` and a vanishing centroid coordinate. Write `Iₖ = {i | αᵢ = λₖ}`. The column
conditions give the trace `λ₀ + λ₁ + λ₂ = 5`. Only the balance and column equations are used;
`Stationary` and `AffineNoncoplanar` stay as hypotheses of the statement.

* **Case (A)** (`equator_of_axis`). Take an axis `k` with `cₖ = 0` such that every other axis `l`
  has `c_l ≠ 0` or `λ_l ≠ λₖ`.
  - Points of `Iₖ` have the other coordinates `c_l/(λₖ − λ_l)`, and the remaining points lie on
    `xₖ = 0`.
  - Distinctness, `cₖ = 0` and `∑ᵢ xᵢₖ² = λₖ > 0` leave exactly two points in `Iₖ`. They are
    mirror images in the plane `xₖ = 0`.
  - This covers Tumanov's Case 1, Case 2 with distinct eigenvalues and Case 3 with at most two
    equal eigenvalues.
* **Case (B), `c_m ≠ 0`** (`equator_of_double`). Here `cₖ = c_l = 0`, `λₖ = λ_l` and `c_m ≠ 0`.
  - Points with `αᵢ = λₖ` share the height `h = c_m/(λₖ − λ_m)`, and the others are poles
    `±e_m`.
  - With zero or two poles, the balance on the `m`-axis and the trace force
    `h (5 + 15h²) = 0` or `h (7 + 9h²) = 0`, so `c_m = 0`.
  - With one pole, the four horizontal parts `w` satisfy `∑ w = ∑ w² = 0`. Since `e₁ = e₂ = e₃ = 0`,
    all the `w⁴` agree, so the four points form a square (`square_of_moments`). The plane through
    the pole and a diagonal gives the reflection (`equator_of_one_pole`).
* **Case (B), `c_m = 0`** (`false_of_isotropic`). All eigenvalues equal `5/3`.
  - `A = I − J/5 − (3/5)G` is a projection with diagonal `1/5`.
  - By Cauchy–Schwarz each entry of its first row is `±1/5`, and the row sum is zero. Five
    signs cannot cancel.

`equator_of_reflection` turns three points on a great circle and a mirrored pair into
`EquatorRepresentation`. It uses `SphericalGeometry.exists_orthogonal_map_pair` to send the
normal to `e₃` and the common horizontal part of the pair to the positive first axis, and then
relabels.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace BigOperators

namespace FivePointEnergy.Tasks.G1.Task_G1_8

open FivePointEnergy FivePointEnergy.TaskStatements.G1

/-! ## Coordinates -/

theorem inner_coords (u v : E3) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem coord_sq_sum (v : UnitSphere) :
    (v : E3) 0 ^ 2 + (v : E3) 1 ^ 2 + (v : E3) 2 ^ 2 = 1 := by
  have h := SphericalGeometry.norm_sq_coordinates (v : E3)
  rw [SphericalGeometry.sphere_norm, one_pow] at h
  linarith

theorem norm_vec3_eq_one {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    ‖SphericalGeometry.vec3 a b c‖ = 1 := by
  have h2 : ‖SphericalGeometry.vec3 a b c‖ ^ 2 = 1 ^ 2 := by
    rw [SphericalGeometry.norm_sq_vec3, h, one_pow]
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp h2

/-! ## Relabelling -/

theorem exists_perm_last_two {p q : Fin 5} (hpq : p ≠ q) :
    ∃ τ : Equiv.Perm (Fin 5), τ 3 = p ∧ τ 4 = q := by
  set τ₁ : Equiv.Perm (Fin 5) := Equiv.swap 4 q with hτ₁
  set p' := τ₁ p with hp'
  have hp'4 : p' ≠ 4 := by
    intro h
    apply hpq
    rw [hp', hτ₁, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at h
    exact h
  refine ⟨(Equiv.swap 3 p').trans τ₁, ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_left, hp', Equiv.swap_apply_self]
  · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by decide) hp'4.symm, hτ₁,
      Equiv.swap_apply_left]

/-! ## The reflection geometry -/

/-- Three points on the great circle orthogonal to `n` and a pair exchanged by the reflection in
that plane give the representation required by Proposition 5.1. -/
theorem equator_of_reflection (X : Config 5) (hX : Valid X) (n : E3) (hn : ‖n‖ = 1)
    {p q : Fin 5} (hpq : p ≠ q) (hp : 0 < ⟪n, (X p : E3)⟫_ℝ)
    (hq : (X q : E3) = (X p : E3) - (2 * ⟪n, (X p : E3)⟫_ℝ) • n)
    (hplane : ∀ i, i ≠ p → i ≠ q → ⟪n, (X i : E3)⟫_ℝ = 0) :
    EquatorRepresentation X := by
  set t := ⟪n, (X p : E3)⟫_ℝ with ht
  set u : E3 := (X p : E3) - t • n with hu
  have hnn : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hun : ⟪n, u⟫_ℝ = 0 := by
    rw [hu, inner_sub_right, inner_smul_right, hnn, ← ht]
    ring
  have hpu : (X p : E3) = u + t • n := by
    rw [hu]
    abel
  have hnorm : ‖u‖ ^ 2 + t ^ 2 = 1 := by
    have h1 : ‖(X p : E3)‖ ^ 2 = 1 := by rw [SphericalGeometry.sphere_norm, one_pow]
    rw [hpu, norm_add_sq_real, inner_smul_right, real_inner_comm, hun, norm_smul, hn,
      Real.norm_eq_abs] at h1
    nlinarith [sq_abs t]
  set r := ‖u‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r < 1 := by nlinarith
  have he3 : ‖SphericalGeometry.vec3 0 0 1‖ = 1 := norm_vec3_eq_one (by norm_num)
  have he1 : ‖SphericalGeometry.vec3 1 0 0‖ = 1 := norm_vec3_eq_one (by norm_num)
  obtain ⟨Q, hQn, hQu⟩ : ∃ Q : E3 ≃ₗᵢ[ℝ] E3, Q n = SphericalGeometry.vec3 0 0 1 ∧
      Q u = r • SphericalGeometry.vec3 1 0 0 := by
    by_cases hu0 : u = 0
    · obtain ⟨Q, hQ, -⟩ := SphericalGeometry.exists_orthogonal_map_pair n n
        (SphericalGeometry.vec3 0 0 1) (SphericalGeometry.vec3 0 0 1)
        (by rw [hn, he3]) (by rw [hn, he3])
        (by rw [hnn, inner_coords]; simp)
      refine ⟨Q, hQ, ?_⟩
      rw [hu0, map_zero, hr, hu0, norm_zero, zero_smul]
    · have hrpos : 0 < r := norm_pos_iff.mpr hu0
      obtain ⟨Q, hQ1, hQ2⟩ := SphericalGeometry.exists_orthogonal_map_pair n (r⁻¹ • u)
        (SphericalGeometry.vec3 0 0 1) (SphericalGeometry.vec3 1 0 0)
        (by rw [hn, he3])
        (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrpos), he1, ← hr,
          inv_mul_cancel₀ hrpos.ne'])
        (by rw [inner_smul_right, hun, mul_zero, inner_coords]; simp)
      refine ⟨Q, hQ1, ?_⟩
      have hsplit : u = r • (r⁻¹ • u) := by
        rw [smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]
      conv_lhs => rw [hsplit]
      rw [map_smul, hQ2]
  have hQp : Q (X p : E3) = SphericalGeometry.vec3 r 0 t := by
    rw [hpu, map_add, map_smul, hQu, hQn]
    ext i
    fin_cases i <;> simp
  have hQq : Q (X q : E3) = SphericalGeometry.vec3 r 0 (-t) := by
    rw [hq, map_sub, map_smul, hQp, hQn]
    ext i
    fin_cases i <;> simp
    ring
  have hts : t = Real.sqrt (1 - r ^ 2) := by
    rw [← Real.sqrt_sq hp.le]
    congr 1
    linarith
  have hz : ∀ i, i ≠ p → i ≠ q → (Q (X i : E3)) 2 = 0 := by
    intro i hip hiq
    have h1 : ⟪Q n, Q (X i : E3)⟫_ℝ = 0 := by
      rw [LinearIsometryEquiv.inner_map_map, hplane i hip hiq]
    rw [hQn, inner_coords] at h1
    simpa using h1
  have hunit : ∀ i, (Q (X i : E3)) 0 ^ 2 + (Q (X i : E3)) 1 ^ 2 + (Q (X i : E3)) 2 ^ 2 = 1 := by
    intro i
    have h := SphericalGeometry.norm_sq_coordinates (Q (X i : E3))
    rw [LinearIsometryEquiv.norm_map, SphericalGeometry.sphere_norm, one_pow] at h
    linarith
  obtain ⟨τ, hτ3, hτ4⟩ := exists_perm_last_two hpq
  set Y : Config 5 := fun i => SphericalGeometry.sphereOrthogonal Q (X (τ i)) with hY
  have hYv : ∀ i, (Y i : E3) = Q (X (τ i) : E3) := fun i => rfl
  have hne : ∀ j : Fin 3, τ ⟨j.val, j.isLt.trans (by decide)⟩ ≠ p ∧
      τ ⟨j.val, j.isLt.trans (by decide)⟩ ≠ q := by
    intro j
    constructor
    · intro h
      rw [← hτ3] at h
      have h' := congrArg Fin.val (τ.injective h)
      simp only at h'
      have := j.isLt
      omega
    · intro h
      rw [← hτ4] at h
      have h' := congrArg Fin.val (τ.injective h)
      simp only at h'
      have := j.isLt
      omega
  set W : Fin 3 → E3 := fun j => Q (X (τ ⟨j.val, j.isLt.trans (by decide)⟩) : E3) with hW
  set z : Fin 3 → ℂ := fun j => ⟨W j 0, W j 1⟩ with hz_def
  refine ⟨Y, ⟨Q, τ.symm, fun i => by rw [hYv, Equiv.apply_symm_apply]⟩, r, ⟨by linarith, hr1⟩,
    z, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have h0 : W i 0 = W j 0 := congrArg Complex.re hij
    have h1 : W i 1 = W j 1 := congrArg Complex.im hij
    have h2 : W i 2 = W j 2 := by
      rw [hW]
      simp only
      rw [hz _ (hne i).1 (hne i).2, hz _ (hne j).1 (hne j).2]
    have hWij : W i = W j := by
      ext k
      fin_cases k
      · exact h0
      · exact h1
      · exact h2
    have hX' := hX (Subtype.ext (Q.injective hWij))
    have hτ' := congrArg Fin.val (τ.injective hX')
    exact Fin.ext hτ'
  · intro j
    have hsq : ‖z j‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_mk]
      have h := hunit (τ ⟨j.val, j.isLt.trans (by decide)⟩)
      rw [hz _ (hne j).1 (hne j).2] at h
      simp only [hW]
      nlinarith [h]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp (by rw [hsq, one_pow])
  · intro j
    rw [hYv]
    ext k
    fin_cases k
    · rfl
    · rfl
    · simp only
      exact hz _ (hne j).1 (hne j).2
  · rw [hYv, hτ3, hQp, hts]
  · rw [hYv, hτ4, hQq, hts]

/-! ## Diagonal equilibrium -/

theorem lam_eq_sum {X : Config 5} {lam : Fin 3 → ℝ} (hD : DiagonalEquilibrium X lam) (k : Fin 3) :
    lam k = ∑ i, (X i : E3) k ^ 2 := by
  have h := hD.columns k k
  simp only [↓reduceIte] at h
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem trace_lam {X : Config 5} {lam : Fin 3 → ℝ} (hD : DiagonalEquilibrium X lam) :
    lam 0 + lam 1 + lam 2 = 5 := by
  rw [lam_eq_sum hD, lam_eq_sum hD, lam_eq_sum hD, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  simp [coord_sq_sum]

/-- Unit vectors with two equal coordinates have equal squares in the third. -/
theorem sq_eq_of_others {v w : UnitSphere} {k : Fin 3}
    (h : ∀ l, l ≠ k → (v : E3) l = (w : E3) l) : (v : E3) k ^ 2 = (w : E3) k ^ 2 := by
  have hv := coord_sq_sum v
  have hw := coord_sq_sum w
  fin_cases k
  · show (v : E3) 0 ^ 2 = (w : E3) 0 ^ 2
    rw [h 1 (by decide), h 2 (by decide)] at hv
    linarith
  · show (v : E3) 1 ^ 2 = (w : E3) 1 ^ 2
    rw [h 0 (by decide), h 2 (by decide)] at hv
    linarith
  · show (v : E3) 2 ^ 2 = (w : E3) 2 ^ 2
    rw [h 0 (by decide), h 1 (by decide)] at hv
    linarith

/-- Case (A): an axis with zero centroid coordinate whose eigenvalue is shared by no other axis
with zero centroid coordinate. -/
theorem equator_of_axis (X : Config 5) (lam : Fin 3 → ℝ) (hX : Valid X)
    (hD : DiagonalEquilibrium X lam) (k : Fin 3) (hk : centroidCoordinate X k = 0)
    (hother : ∀ l, l ≠ k → centroidCoordinate X l ≠ 0 ∨ lam l ≠ lam k) :
    EquatorRepresentation X := by
  have hfix : ∀ i, alpha X i = lam k → ∀ l, l ≠ k →
      (X i : E3) l = centroidCoordinate X l / (lam k - lam l) := by
    intro i hi l hl
    have hb := hD.balance i l
    rw [hi] at hb
    have hne : lam k - lam l ≠ 0 := by
      rcases hother l hl with hc | hlam
      · intro h0
        rw [h0, zero_mul] at hb
        exact hc hb.symm
      · exact sub_ne_zero.mpr (Ne.symm hlam)
    rw [eq_div_iff hne, ← hb]
    ring
  have hzero : ∀ i, alpha X i ≠ lam k → (X i : E3) k = 0 := by
    intro i hi
    have hb := hD.balance i k
    rw [hk] at hb
    rcases mul_eq_zero.mp hb with h | h
    · exact absurd (sub_eq_zero.mp h) hi
    · exact h
  have hothers : ∀ i j, alpha X i = lam k → alpha X j = lam k →
      ∀ l, l ≠ k → (X i : E3) l = (X j : E3) l := by
    intro i j hi hj l hl
    rw [hfix i hi l hl, hfix j hj l hl]
  have hsame : ∀ i j, alpha X i = lam k → alpha X j = lam k →
      (X i : E3) k = (X j : E3) k → i = j := by
    intro i j hi hj hij
    apply hX
    apply Subtype.ext
    ext l
    by_cases hl : l = k
    · subst hl
      exact hij
    · exact hothers i j hi hj l hl
  have hsq : ∀ i j, alpha X i = lam k → alpha X j = lam k →
      (X i : E3) k ^ 2 = (X j : E3) k ^ 2 :=
    fun i j hi hj => sq_eq_of_others (hothers i j hi hj)
  obtain ⟨p, hp⟩ : ∃ p, (X p : E3) k ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have h0 : ∑ i, (X i : E3) k ^ 2 = 0 := by simp [h]
    have := hD.positive k
    rw [lam_eq_sum hD, h0] at this
    exact lt_irrefl 0 this
  have hpI : alpha X p = lam k := by
    by_contra h
    exact hp (hzero p h)
  obtain ⟨q, hqI, hq⟩ : ∃ q, alpha X q = lam k ∧ (X q : E3) k = -(X p : E3) k := by
    by_contra hnone
    simp only [not_exists, not_and] at hnone
    have hrest : ∀ i, i ≠ p → (X i : E3) k = 0 := by
      intro i hip
      by_contra hi
      have hiI : alpha X i = lam k := by
        by_contra h
        exact hi (hzero i h)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq i p hiI hpI) with h | h
      · exact hip (hsame i p hiI hpI h)
      · exact hnone i hiI h
    have hsum : centroidCoordinate X k = (X p : E3) k := by
      unfold centroidCoordinate
      exact Finset.sum_eq_single p (fun i _ hip => hrest i hip) (by simp)
    exact hp (hsum.symm.trans hk)
  have hpq : p ≠ q := by
    intro h
    rw [← h] at hq
    exact hp (by linarith)
  have hplane : ∀ i, i ≠ p → i ≠ q → (X i : E3) k = 0 := by
    intro i hip hiq
    by_contra hi
    have hiI : alpha X i = lam k := by
      by_contra h
      exact hi (hzero i h)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq i p hiI hpI) with h | h
    · exact hip (hsame i p hiI hpI h)
    · exact hiq (hsame i q hiI hqI (h.trans hq.symm))
  set e : E3 := EuclideanSpace.single k 1 with he_def
  have he : ‖e‖ = 1 := by simp [e]
  have hinner : ∀ v : E3, ⟪e, v⟫_ℝ = v k := by
    intro v
    simp [e, EuclideanSpace.inner_single_left]
  have hrefl : ∀ a b, alpha X a = lam k → alpha X b = lam k →
      (X b : E3) k = -(X a : E3) k →
      (X b : E3) = (X a : E3) - (2 * ⟪e, (X a : E3)⟫_ℝ) • e := by
    intro a b ha hb hab
    rw [hinner]
    ext l
    by_cases hl : l = k
    · subst hl
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e, PiLp.single_eq_same]
      linarith
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e, PiLp.single_apply, hl,
        ↓reduceIte, mul_zero, sub_zero]
      exact hothers b a hb ha l hl
  rcases lt_or_gt_of_ne hp with hneg | hpos
  · apply equator_of_reflection X hX e he (Ne.symm hpq)
    · rw [hinner, hq]
      linarith
    · exact hrefl q p hqI hpI (by rw [hq]; ring)
    · intro i hiq hip
      rw [hinner]
      exact hplane i hip hiq
  · apply equator_of_reflection X hX e he hpq
    · rw [hinner]
      exact hpos
    · exact hrefl p q hpI hqI hq
    · intro i hip hiq
      rw [hinner]
      exact hplane i hip hiq

/-! ## Zero centroid with three equal eigenvalues -/

section Isotropic

variable (x : Fin 5 → Fin 3 → ℝ)

/-- The Gram matrix of five vectors of `ℝ³`. -/
def gram (i j : Fin 5) : ℝ := ∑ k, x i k * x j k

/-- The complementary matrix `I − J/5 − (3/5)G`. -/
def compl (i j : Fin 5) : ℝ := (if i = j then 1 else 0) - (1 / 5 + 3 / 5 * gram x i j)

theorem gram_symm (i j : Fin 5) : gram x i j = gram x j i :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem gram_row {x : Fin 5 → Fin 3 → ℝ} (c : ∀ k, ∑ i, x i k = 0) (i : Fin 5) :
    ∑ j, gram x i j = 0 := by
  unfold gram
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, c, mul_zero, Finset.sum_const_zero]

theorem gram_sq {x : Fin 5 → Fin 3 → ℝ}
    (hcol : ∀ k l, ∑ i, x i k * x i l = if k = l then 5 / 3 else 0) (i l : Fin 5) :
    ∑ j, gram x i j * gram x j l = 5 / 3 * gram x i l := by
  have c00 := hcol 0 0
  have c01 := hcol 0 1
  have c02 := hcol 0 2
  have c10 := hcol 1 0
  have c11 := hcol 1 1
  have c12 := hcol 1 2
  have c20 := hcol 2 0
  have c21 := hcol 2 1
  have c22 := hcol 2 2
  simp only [Fin.sum_univ_five, Fin.isValue, ↓reduceIte, Fin.reduceEq] at c00 c01 c02 c10
  simp only [Fin.sum_univ_five, Fin.isValue, ↓reduceIte, Fin.reduceEq] at c11 c12 c20 c21 c22
  simp only [gram, Fin.sum_univ_five, Fin.sum_univ_three]
  linear_combination (x i 0 * x l 0) * c00 + (x i 0 * x l 1) * c01 + (x i 0 * x l 2) * c02 +
    (x i 1 * x l 0) * c10 + (x i 1 * x l 1) * c11 + (x i 1 * x l 2) * c12 +
    (x i 2 * x l 0) * c20 + (x i 2 * x l 1) * c21 + (x i 2 * x l 2) * c22

theorem compl_symm (i j : Fin 5) : compl x i j = compl x j i := by
  unfold compl
  rw [gram_symm x i j]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

theorem compl_idem {x : Fin 5 → Fin 3 → ℝ}
    (hcol : ∀ k l, ∑ i, x i k * x i l = if k = l then 5 / 3 else 0)
    (c : ∀ k, ∑ i, x i k = 0) (i l : Fin 5) :
    ∑ j, compl x i j * compl x j l = compl x i l := by
  have e1 := gram_row c i
  have e2 : ∑ j, gram x j l = 0 := by
    rw [← gram_row c l]
    exact Finset.sum_congr rfl fun j _ => gram_symm x j l
  have e3 := gram_sq hcol i l
  have hB : ∑ j, (1 / 5 + 3 / 5 * gram x i j) * (1 / 5 + 3 / 5 * gram x j l) =
      1 / 5 + 3 / 5 * gram x i l := by
    calc ∑ j, (1 / 5 + 3 / 5 * gram x i j) * (1 / 5 + 3 / 5 * gram x j l)
        = ∑ j, (1 / 25 + 3 / 25 * gram x j l + 3 / 25 * gram x i j +
            9 / 25 * (gram x i j * gram x j l)) :=
          Finset.sum_congr rfl fun j _ => by ring
      _ = 5 * (1 / 25) + 3 / 25 * ∑ j, gram x j l + 3 / 25 * ∑ j, gram x i j +
          9 / 25 * ∑ j, gram x i j * gram x j l := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
      _ = 1 / 5 + 3 / 5 * gram x i l := by
          rw [e1, e2, e3]
          ring
  have hexp : ∀ j, compl x i j * compl x j l =
      (if i = j then (if j = l then (1 : ℝ) else 0) else 0) -
        (if i = j then 1 / 5 + 3 / 5 * gram x j l else 0) -
        (if j = l then 1 / 5 + 3 / 5 * gram x i j else 0) +
        (1 / 5 + 3 / 5 * gram x i j) * (1 / 5 + 3 / 5 * gram x j l) := by
    intro j
    unfold compl
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun j _ => hexp j, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq, Finset.sum_ite_eq', hB]
  simp only [Finset.mem_univ, ↓reduceIte]
  unfold compl
  ring

theorem five_signs (a : Fin 5 → ℝ) (h : ∀ j, a j = 1 / 5 ∨ a j = -(1 / 5)) :
    a 0 + a 1 + a 2 + a 3 + a 4 ≠ 0 := by
  rcases h 0 with h0 | h0 <;> rcases h 1 with h1 | h1 <;> rcases h 2 with h2 | h2 <;>
    rcases h 3 with h3 | h3 <;> rcases h 4 with h4 | h4 <;>
    · rw [h0, h1, h2, h3, h4]
      norm_num

/-- Five unit vectors of `ℝ³` with zero sum cannot have the isotropic frame
`∑ xᵢ xᵢᵀ = (5/3) I`. -/
theorem false_of_frame {x : Fin 5 → Fin 3 → ℝ}
    (hcol : ∀ k l, ∑ i, x i k * x i l = if k = l then 5 / 3 else 0)
    (hunit : ∀ i, x i 0 ^ 2 + x i 1 ^ 2 + x i 2 ^ 2 = 1)
    (c : ∀ k, ∑ i, x i k = 0) : False := by
  have hdiag : ∀ i, compl x i i = 1 / 5 := by
    intro i
    have hg : gram x i i = 1 := by
      simp only [gram, Fin.sum_univ_three]
      nlinarith [hunit i]
    simp only [compl, hg, ↓reduceIte]
    norm_num
  have hrowsq : ∀ i, ∑ j, compl x i j ^ 2 = 1 / 5 := by
    intro i
    rw [← hdiag i, ← compl_idem hcol c i i]
    exact Finset.sum_congr rfl fun j _ => by rw [compl_symm x j i]; ring
  have hbound : ∀ j, compl x 0 j ^ 2 ≤ 1 / 25 := by
    intro j
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun l => compl x 0 l)
      (fun l => compl x l j)
    have hcolsq : ∑ l, compl x l j ^ 2 = 1 / 5 := by
      rw [← hrowsq j]
      exact Finset.sum_congr rfl fun l _ => by rw [compl_symm x l j]
    rw [compl_idem hcol c 0 j, hrowsq 0, hcolsq] at h
    linarith
  have hrow : ∑ j, compl x 0 j = 0 := by
    have h1 : ∑ j, compl x 0 j =
        ∑ j, (if (0 : Fin 5) = j then (1 : ℝ) else 0) - ∑ j, (1 / 5 + 3 / 5 * gram x 0 j) := by
      rw [← Finset.sum_sub_distrib]
      rfl
    rw [h1, Finset.sum_ite_eq, Finset.sum_add_distrib, ← Finset.mul_sum, gram_row c 0]
    simp
  have hsq5 := hrowsq 0
  rw [Fin.sum_univ_five] at hsq5 hrow
  have b0 := hbound 0
  have b1 := hbound 1
  have b2 := hbound 2
  have b3 := hbound 3
  have b4 := hbound 4
  refine five_signs (compl x 0) (fun j => ?_) hrow
  have hj : compl x 0 j ^ 2 = (1 / 5) ^ 2 := by
    have hj' := hbound j
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj' ⊢ <;> nlinarith
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hj

end Isotropic

/-- Zero centroid and three equal eigenvalues are incompatible. -/
theorem false_of_isotropic (X : Config 5) (lam : Fin 3 → ℝ) (hD : DiagonalEquilibrium X lam)
    (hc : ∀ k, centroidCoordinate X k = 0) (h01 : lam 1 = lam 0) (h02 : lam 2 = lam 0) :
    False := by
  have htr := trace_lam hD
  have hl : ∀ k, lam k = 5 / 3 := by
    intro k
    fin_cases k
    · show lam 0 = 5 / 3
      linarith
    · show lam 1 = 5 / 3
      linarith
    · show lam 2 = 5 / 3
      linarith
  refine false_of_frame (x := fun i k => (X i : E3) k) (fun k l => ?_)
    (fun i => coord_sq_sum (X i)) hc
  rw [hD.columns k l]
  split_ifs with h
  · exact hl k
  · rfl

/-! ## Finite bookkeeping -/

theorem sum_fin3 (f : Fin 3 → ℝ) {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∑ k, f k = f a + f b + f c := by
  rw [Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all <;> ring

theorem fin3_cases {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (j : Fin 3) :
    j = a ∨ j = b ∨ j = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases j <;> simp_all

theorem sum_perm5 (f : Fin 5 → ℝ) (τ : Equiv.Perm (Fin 5)) :
    ∑ i, f i = f (τ 0) + f (τ 1) + f (τ 2) + f (τ 3) + f (τ 4) := by
  rw [← Equiv.sum_comp τ, Fin.sum_univ_five]

/-! ## Four points of a latitude circle -/

theorem fourth_root {x a : ℂ} (h : x ^ 4 = a ^ 4) (hxa : x ≠ a) :
    x = -a ∨ x = Complex.I * a ∨ x = -(Complex.I * a) := by
  have hprod : (x - a) * (x + a) * (x - Complex.I * a) * (x + Complex.I * a) = 0 := by
    linear_combination h + (a ^ 4 - a ^ 2 * x ^ 2) * Complex.I_sq
  rcases mul_eq_zero.mp hprod with h3 | h3
  · rcases mul_eq_zero.mp h3 with h2 | h2
    · rcases mul_eq_zero.mp h2 with h1 | h1
      · exact absurd (sub_eq_zero.mp h1) hxa
      · exact Or.inl (eq_neg_of_add_eq_zero_left h1)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
  · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h3))

/-- Four distinct complex numbers of equal nonzero modulus whose sum and sum of squares vanish
form a square. -/
theorem square_of_moments {a b c d : ℂ} {s : ℝ} (hs : s ≠ 0)
    (ha : Complex.normSq a = s) (hb : Complex.normSq b = s) (hc : Complex.normSq c = s)
    (hd : Complex.normSq d = s)
    (h1 : a + b + c + d = 0) (h2 : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 0)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (b = -a ∧ d = -c ∧ (c = Complex.I * a ∨ c = -(Complex.I * a))) ∨
    (c = -a ∧ d = -b ∧ (b = Complex.I * a ∨ b = -(Complex.I * a))) ∨
    (d = -a ∧ c = -b ∧ (b = Complex.I * a ∨ b = -(Complex.I * a))) := by
  have hne : ∀ z : ℂ, Complex.normSq z = s → z ≠ 0 := by
    intro z hz h0
    rw [h0, map_zero] at hz
    exact hs hz.symm
  have hconj : ∀ z : ℂ, Complex.normSq z = s → (starRingEnd ℂ) z = (s : ℂ) / z := by
    intro z hz
    rw [eq_div_iff (hne z hz), mul_comm, Complex.mul_conj, hz]
  have a0 := hne a ha
  have b0 := hne b hb
  have c0 := hne c hc
  have d0 := hne d hd
  have hsum : (starRingEnd ℂ) (a + b + c + d) = 0 := by rw [h1, map_zero]
  rw [map_add, map_add, map_add, hconj a ha, hconj b hb, hconj c hc, hconj d hd] at hsum
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have he3 : b * c * d + a * c * d + a * b * d + a * b * c = 0 := by
    have h := hsum
    field_simp at h
    have h' : (s : ℂ) * (b * c * d + a * c * d + a * b * d + a * b * c) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp h' with h'' | h''
    · exact absurd h'' hs'
    · exact h''
  have he2 : a * b + a * c + a * d + b * c + b * d + c * d = 0 := by
    linear_combination (1 / 2 : ℂ) * (a + b + c + d) * h1 - (1 / 2 : ℂ) * h2
  have hpow : ∀ x : ℂ, x = b ∨ x = c ∨ x = d → x ^ 4 = a ^ 4 := by
    intro x hx
    have hx0 : (x - a) * (x - b) * (x - c) * (x - d) = 0 := by
      rcases hx with rfl | rfl | rfl <;> ring
    linear_combination hx0 + (x ^ 3 - a ^ 3) * h1 - (x ^ 2 - a ^ 2) * he2 +
      (x - a) * he3
  have hbq := fourth_root (hpow b (Or.inl rfl)) (Ne.symm hab)
  have hcq := fourth_root (hpow c (Or.inr (Or.inl rfl))) (Ne.symm hac)
  have hdq := fourth_root (hpow d (Or.inr (Or.inr rfl))) (Ne.symm had)
  rcases hbq with hb' | hb' | hb' <;> rcases hcq with hc' | hc' | hc' <;>
    rcases hdq with hd' | hd' | hd' <;>
    first
    | exact absurd (hb'.trans hc'.symm) hbc
    | exact absurd (hb'.trans hd'.symm) hbd
    | exact absurd (hc'.trans hd'.symm) hcd
    | exact Or.inl ⟨hb', by simp only [hd', hc'], Or.inl hc'⟩
    | exact Or.inl ⟨hb', by simp only [hd', hc', neg_neg], Or.inr hc'⟩
    | exact Or.inr (Or.inl ⟨hc', by simp only [hd', hb'], Or.inl hb'⟩)
    | exact Or.inr (Or.inl ⟨hc', by simp only [hd', hb', neg_neg], Or.inr hb'⟩)
    | exact Or.inr (Or.inr ⟨hd', by simp only [hc', hb'], Or.inl hb'⟩)
    | exact Or.inr (Or.inr ⟨hd', by simp only [hc', hb', neg_neg], Or.inr hb'⟩)

/-- A reflection in a vertical plane: the pair `p, q` is exchanged by the reflection in the
plane spanned by the `m`-axis and the horizontal direction orthogonal to `p`. -/
theorem equator_of_horizontal (X : Config 5) (hX : Valid X) {k l m : Fin 3} (hkl : k ≠ l)
    (hkm : k ≠ m) (hlm : l ≠ m) {p q : Fin 5} (hpq : p ≠ q)
    (hp0 : (X p : E3) k ^ 2 + (X p : E3) l ^ 2 ≠ 0)
    (hqk : (X q : E3) k = -(X p : E3) k) (hql : (X q : E3) l = -(X p : E3) l)
    (hqm : (X q : E3) m = (X p : E3) m)
    (hplane : ∀ i, i ≠ p → i ≠ q →
      (X p : E3) k * (X i : E3) k + (X p : E3) l * (X i : E3) l = 0) :
    EquatorRepresentation X := by
  set a := (X p : E3) k with ha
  set b := (X p : E3) l with hb
  have hs : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hp0)
  set σ := Real.sqrt (a ^ 2 + b ^ 2) with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.mpr hs
  have hσ2 : σ ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hs.le
  set n : E3 := σ⁻¹ • (a • EuclideanSpace.single k 1 + b • EuclideanSpace.single l 1) with hn
  have hinner : ∀ v : E3, ⟪n, v⟫_ℝ = σ⁻¹ * (a * v k + b * v l) := by
    intro v
    rw [hn, real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
    simp
  have hcoord : ∀ j, n j = σ⁻¹ * (a * (if j = k then 1 else 0) + b * (if j = l then 1 else 0)) := by
    intro j
    simp only [hn, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, PiLp.single_apply]
  have hnk : n k = σ⁻¹ * a := by
    rw [hcoord]
    simp [hkl]
  have hnl : n l = σ⁻¹ * b := by
    rw [hcoord]
    simp [Ne.symm hkl]
  have hnm : n m = 0 := by
    rw [hcoord]
    simp [Ne.symm hkm, Ne.symm hlm]
  have hnorm : ‖n‖ = 1 := by
    have h2 : ‖n‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hinner, hnk, hnl]
      field_simp
      linarith
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp (by rw [h2, one_pow])
  have hnp : ⟪n, (X p : E3)⟫_ℝ = σ := by
    rw [hinner, ← ha, ← hb]
    field_simp
    linarith
  apply equator_of_reflection X hX n hnorm hpq (by rw [hnp]; exact hσ0)
  · rw [hnp]
    ext j
    rcases fin3_cases hkl hkm hlm j with rfl | rfl | rfl
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hnk, hqk]
      field_simp
      ring
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hnl, hql]
      field_simp
      ring
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hnm, hqm]
      ring
  · intro i hip hiq
    rw [hinner, hplane i hip hiq, mul_zero]

theorem perp_of_I {z w : ℂ} (h : z = Complex.I * w ∨ z = -(Complex.I * w)) :
    z.re * w.re + z.im * w.im = 0 := by
  rcases h with rfl | rfl <;> simp <;> ring

/-- One pole on the `m`-axis and four points on a latitude circle. -/
theorem equator_of_one_pole (X : Config 5) (hX : Valid X) {k l m : Fin 3} (hkl : k ≠ l)
    (hkm : k ≠ m) (hlm : l ≠ m) {a : Fin 5} {g : ℝ}
    (hak : (X a : E3) k = 0) (hal : (X a : E3) l = 0)
    (hlat : ∀ i, i ≠ a → (X i : E3) m = g)
    (hunit : ∀ i, (X i : E3) k ^ 2 + (X i : E3) l ^ 2 + (X i : E3) m ^ 2 = 1)
    (hsk : ∑ i, (X i : E3) k = 0) (hsl : ∑ i, (X i : E3) l = 0)
    (hsq : ∑ i, (X i : E3) k ^ 2 = ∑ i, (X i : E3) l ^ 2)
    (hcross : ∑ i, (X i : E3) k * (X i : E3) l = 0) :
    EquatorRepresentation X := by
  set τ : Equiv.Perm (Fin 5) := Equiv.swap 4 a with hτ
  have hτ4 : τ 4 = a := Equiv.swap_apply_left 4 a
  have hτne : ∀ j : Fin 5, j ≠ 4 → τ j ≠ a :=
    fun j hj h => hj (τ.injective (h.trans hτ4.symm))
  have hm' : ∀ j : Fin 5, j ≠ 4 → (X (τ j) : E3) m = g := fun j hj => hlat _ (hτne j hj)
  have hext : ∀ i j, (X i : E3) k = (X j : E3) k → (X i : E3) l = (X j : E3) l →
      (X i : E3) m = (X j : E3) m → i = j := by
    intro i j h1 h2 h3
    apply hX
    apply Subtype.ext
    ext t
    rcases fin3_cases hkl hkm hlm t with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
  let ζ : Fin 5 → ℂ := fun j => ⟨(X (τ j) : E3) k, (X (τ j) : E3) l⟩
  have hre : ∀ j, (ζ j).re = (X (τ j) : E3) k := fun j => rfl
  have him : ∀ j, (ζ j).im = (X (τ j) : E3) l := fun j => rfl
  have hnorm : ∀ j : Fin 5, j ≠ 4 → Complex.normSq (ζ j) = 1 - g ^ 2 := by
    intro j hj
    rw [Complex.normSq_apply, hre, him]
    have h := hunit (τ j)
    rw [hm' j hj] at h
    linarith
  have hs : 1 - g ^ 2 ≠ 0 := by
    intro hs0
    have h0 := hnorm 0 (by decide)
    have h1 := hnorm 1 (by decide)
    rw [hs0, Complex.normSq_eq_zero] at h0 h1
    have h01 := hext (τ 0) (τ 1) (by rw [← hre, ← hre, h0, h1]) (by rw [← him, ← him, h0, h1])
      (by rw [hm' 0 (by decide), hm' 1 (by decide)])
    exact absurd (τ.injective h01) (by decide)
  have hsum : ζ 0 + ζ 1 + ζ 2 + ζ 3 = 0 := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.zero_re, hre]
      have h := sum_perm5 (fun i => (X i : E3) k) τ
      simp only [hτ4, hak] at h
      linarith
    · simp only [Complex.add_im, Complex.zero_im, him]
      have h := sum_perm5 (fun i => (X i : E3) l) τ
      simp only [hτ4, hal] at h
      linarith
  have hsum2 : ζ 0 ^ 2 + ζ 1 ^ 2 + ζ 2 ^ 2 + ζ 3 ^ 2 = 0 := by
    apply Complex.ext
    · simp only [sq, Complex.add_re, Complex.mul_re, Complex.zero_re, hre, him]
      have h1 := sum_perm5 (fun i => (X i : E3) k ^ 2) τ
      have h2 := sum_perm5 (fun i => (X i : E3) l ^ 2) τ
      simp only [hτ4, hak, hal] at h1 h2
      nlinarith
    · simp only [sq, Complex.add_im, Complex.mul_im, Complex.zero_im, hre, him]
      have h3 := sum_perm5 (fun i => (X i : E3) k * (X i : E3) l) τ
      simp only [hτ4, hak, zero_mul] at h3
      linarith
  have hdist : ∀ i j : Fin 5, i ≠ 4 → j ≠ 4 → i ≠ j → ζ i ≠ ζ j := by
    intro i j hi hj hij h
    apply hij
    apply τ.injective
    exact hext _ _ (by rw [← hre, ← hre, h]) (by rw [← him, ← him, h])
      (by rw [hm' i hi, hm' j hj])
  have hpos : ∀ j : Fin 5, j ≠ 4 →
      (X (τ j) : E3) k ^ 2 + (X (τ j) : E3) l ^ 2 ≠ 0 := by
    intro j hj
    have h := hnorm j hj
    rw [Complex.normSq_apply, hre, him] at h
    rw [sq, sq, h]
    exact hs
  have hnegre : ∀ i j, ζ i = -ζ j → (X (τ i) : E3) k = -(X (τ j) : E3) k := by
    intro i j h
    rw [← hre, ← hre, h, Complex.neg_re]
  have hnegim : ∀ i j, ζ i = -ζ j → (X (τ i) : E3) l = -(X (τ j) : E3) l := by
    intro i j h
    rw [← him, ← him, h, Complex.neg_im]
  have hperp : ∀ p i, (ζ p).re * (ζ i).re + (ζ p).im * (ζ i).im = 0 →
      (X (τ p) : E3) k * (X (τ i) : E3) k + (X (τ p) : E3) l * (X (τ i) : E3) l = 0 :=
    fun p i h => h
  have hperpneg : ∀ p i j, ζ i = -ζ j →
      (ζ p).re * (ζ j).re + (ζ p).im * (ζ j).im = 0 →
      (X (τ p) : E3) k * (X (τ i) : E3) k + (X (τ p) : E3) l * (X (τ i) : E3) l = 0 := by
    intro p i j hij h
    rw [hnegre i j hij, hnegim i j hij]
    have h' : (X (τ p) : E3) k * (X (τ j) : E3) k + (X (τ p) : E3) l * (X (τ j) : E3) l = 0 :=
      h
    linarith
  have hpole : ∀ p, (X (τ p) : E3) k * (X (τ 4) : E3) k +
      (X (τ p) : E3) l * (X (τ 4) : E3) l = 0 := by
    intro p
    rw [hτ4, hak, hal]
    ring
  have hlabel : ∀ i, ∃ j, τ j = i := fun i => ⟨τ.symm i, τ.apply_symm_apply i⟩
  have d01 := hdist 0 1 (by decide) (by decide) (by decide)
  have d02 := hdist 0 2 (by decide) (by decide) (by decide)
  have d03 := hdist 0 3 (by decide) (by decide) (by decide)
  have d12 := hdist 1 2 (by decide) (by decide) (by decide)
  have d13 := hdist 1 3 (by decide) (by decide) (by decide)
  have d23 := hdist 2 3 (by decide) (by decide) (by decide)
  rcases square_of_moments hs (hnorm 0 (by decide)) (hnorm 1 (by decide)) (hnorm 2 (by decide))
      (hnorm 3 (by decide)) hsum hsum2 d01 d02 d03 d12 d13 d23 with
    ⟨hb, hd, hc⟩ | ⟨hc, hd, hb⟩ | ⟨hd, hc, hb⟩
  · refine equator_of_horizontal X hX hkl hkm hlm (p := τ 2) (q := τ 3)
      (fun h => absurd (τ.injective h) (by decide)) (hpos 2 (by decide)) (hnegre 3 2 hd)
      (hnegim 3 2 hd) (by rw [hm' 3 (by decide), hm' 2 (by decide)]) ?_
    intro i hip hiq
    obtain ⟨j, rfl⟩ := hlabel i
    fin_cases j
    · exact hperp 2 0 (perp_of_I hc)
    · exact hperpneg 2 1 0 hb (perp_of_I hc)
    · exact absurd rfl hip
    · exact absurd rfl hiq
    · exact hpole 2
  · refine equator_of_horizontal X hX hkl hkm hlm (p := τ 1) (q := τ 3)
      (fun h => absurd (τ.injective h) (by decide)) (hpos 1 (by decide)) (hnegre 3 1 hd)
      (hnegim 3 1 hd) (by rw [hm' 3 (by decide), hm' 1 (by decide)]) ?_
    intro i hip hiq
    obtain ⟨j, rfl⟩ := hlabel i
    fin_cases j
    · exact hperp 1 0 (perp_of_I hb)
    · exact absurd rfl hip
    · exact hperpneg 1 2 0 hc (perp_of_I hb)
    · exact absurd rfl hiq
    · exact hpole 1
  · refine equator_of_horizontal X hX hkl hkm hlm (p := τ 1) (q := τ 2)
      (fun h => absurd (τ.injective h) (by decide)) (hpos 1 (by decide)) (hnegre 2 1 hc)
      (hnegim 2 1 hc) (by rw [hm' 2 (by decide), hm' 1 (by decide)]) ?_
    intro i hip hiq
    obtain ⟨j, rfl⟩ := hlabel i
    fin_cases j
    · exact hperp 1 0 (perp_of_I hb)
    · exact absurd rfl hip
    · exact absurd rfl hiq
    · exact hperpneg 1 3 0 hd (perp_of_I hb)
    · exact hpole 1

/-- Case (B) with a nonzero centroid coordinate on the third axis. -/
theorem equator_of_double (X : Config 5) (lam : Fin 3 → ℝ) (hX : Valid X)
    (hD : DiagonalEquilibrium X lam) {k l m : Fin 3} (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m)
    (hk : centroidCoordinate X k = 0) (hl : centroidCoordinate X l = 0) (hlam : lam l = lam k)
    (hm : centroidCoordinate X m ≠ 0) :
    EquatorRepresentation X := by
  have htr : 2 * lam k + lam m = 5 := by
    have h := trace_lam hD
    have h3 := sum_fin3 lam hkl hkm hlm
    rw [Fin.sum_univ_three] at h3
    linarith
  have hunit : ∀ i, (X i : E3) k ^ 2 + (X i : E3) l ^ 2 + (X i : E3) m ^ 2 = 1 := by
    intro i
    have h := coord_sq_sum (X i)
    have h3 := sum_fin3 (fun j => (X i : E3) j ^ 2) hkl hkm hlm
    rw [Fin.sum_univ_three] at h3
    linarith
  have hlat : ∀ i, alpha X i = lam k →
      (lam k - lam m) * (X i : E3) m = centroidCoordinate X m := by
    intro i hi
    have hb := hD.balance i m
    rwa [hi] at hb
  have hpk : ∀ i, alpha X i ≠ lam k → (X i : E3) k = 0 := by
    intro i hi
    have hb := hD.balance i k
    rw [hk] at hb
    exact (mul_eq_zero.mp hb).resolve_left (sub_ne_zero.mpr hi)
  have hpl : ∀ i, alpha X i ≠ lam k → (X i : E3) l = 0 := by
    intro i hi
    have hb := hD.balance i l
    rw [hl, hlam] at hb
    exact (mul_eq_zero.mp hb).resolve_left (sub_ne_zero.mpr hi)
  have hpm : ∀ i, alpha X i ≠ lam k → (X i : E3) m ^ 2 = 1 := by
    intro i hi
    have h := hunit i
    rw [hpk i hi, hpl i hi] at h
    linarith
  have hext : ∀ i j, (X i : E3) k = (X j : E3) k → (X i : E3) l = (X j : E3) l →
      (X i : E3) m = (X j : E3) m → i = j := by
    intro i j h1 h2 h3
    apply hX
    apply Subtype.ext
    ext t
    rcases fin3_cases hkl hkm hlm t with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
  have hden : ∀ i, alpha X i = lam k → lam k - lam m ≠ 0 := by
    intro i hi h0
    have h := hlat i hi
    rw [h0, zero_mul] at h
    exact hm h.symm
  set g := centroidCoordinate X m / (lam k - lam m) with hg
  have hheight : ∀ i, alpha X i = lam k → (X i : E3) m = g := by
    intro i hi
    rw [hg, eq_div_iff (hden i hi), mul_comm]
    exact hlat i hi
  have hsum : centroidCoordinate X m = ∑ i, (X i : E3) m := rfl
  have hsq : lam m = ∑ i, (X i : E3) m ^ 2 := lam_eq_sum hD m
  by_cases hP : ∃ a, alpha X a ≠ lam k
  · obtain ⟨a, ha⟩ := hP
    by_cases hP2 : ∃ b, b ≠ a ∧ alpha X b ≠ lam k
    · exfalso
      obtain ⟨b, hba, hb⟩ := hP2
      have hab : (X b : E3) m = -(X a : E3) m := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((hpm b hb).trans (hpm a ha).symm) with h | h
        · exact absurd (hext b a (by rw [hpk b hb, hpk a ha]) (by rw [hpl b hb, hpl a ha]) h)
            hba
        · exact h
      obtain ⟨τ, hτ3, hτ4⟩ := exists_perm_last_two (Ne.symm hba)
      have hlatτ : ∀ j : Fin 5, j ≠ 3 → j ≠ 4 → alpha X (τ j) = lam k := by
        intro j hj3 hj4
        by_contra hj
        have hja : τ j ≠ a := fun h => hj3 (τ.injective (h.trans hτ3.symm))
        have hjb : τ j ≠ b := fun h => hj4 (τ.injective (h.trans hτ4.symm))
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((hpm _ hj).trans (hpm a ha).symm) with h | h
        · exact hja (hext _ a (by rw [hpk _ hj, hpk a ha]) (by rw [hpl _ hj, hpl a ha]) h)
        · exact hjb (hext _ b (by rw [hpk _ hj, hpk b hb]) (by rw [hpl _ hj, hpl b hb])
            (by rw [h, hab]))
      have h0 := hlatτ 0 (by decide) (by decide)
      have h1 := hlatτ 1 (by decide) (by decide)
      have h2 := hlatτ 2 (by decide) (by decide)
      have hcm : centroidCoordinate X m = 3 * g := by
        rw [hsum, sum_perm5 _ τ, hτ3, hτ4, hheight _ h0, hheight _ h1, hheight _ h2, hab]
        ring
      have hlm : lam m = 3 * g ^ 2 + 2 := by
        rw [hsq, sum_perm5 _ τ, hτ3, hτ4, hheight _ h0, hheight _ h1, hheight _ h2, hab,
          neg_sq, hpm a ha]
        ring
      have hbal := hlat _ h0
      rw [hheight _ h0] at hbal
      have hg0 : g ≠ 0 := by
        intro h
        rw [h, mul_zero] at hcm
        exact hm hcm
      have hzero : g * (7 + 9 * g ^ 2) = 0 := by
        linear_combination (-2) * hbal + g * htr + (-2) * hcm + (-3 * g) * hlm
      rcases mul_eq_zero.mp hzero with h | h
      · exact hg0 h
      · nlinarith [sq_nonneg g]
    · simp only [not_exists, not_and, not_not] at hP2
      refine equator_of_one_pole X hX hkl hkm hlm (hpk a ha) (hpl a ha)
        (fun i hia => hheight i (hP2 i hia)) hunit hk hl ?_ ?_
      · rw [← lam_eq_sum hD k, ← lam_eq_sum hD l, hlam]
      · have h := hD.columns k l
        simp only [hkl, ↓reduceIte] at h
        exact h
  · exfalso
    simp only [not_exists, not_not] at hP
    have hcm : centroidCoordinate X m = 5 * g := by
      rw [hsum, Finset.sum_congr rfl fun i _ => hheight i (hP i)]
      simp
    have hlm : lam m = 5 * g ^ 2 := by
      rw [hsq, Finset.sum_congr rfl fun i _ => by rw [hheight i (hP i)]]
      simp
    have hbal := hlat 0 (hP 0)
    rw [hheight 0 (hP 0)] at hbal
    have hg0 : g ≠ 0 := by
      intro h
      rw [h, mul_zero] at hcm
      exact hm hcm
    have hzero : g * (5 + 15 * g ^ 2) = 0 := by
      linear_combination (-2) * hbal + g * htr + (-2) * hcm + (-3 * g) * hlm
    rcases mul_eq_zero.mp hzero with h | h
    · exact hg0 h
    · nlinarith [sq_nonneg g]

theorem exists_third (a b : Fin 3) : ∃ c, c ≠ a ∧ c ≠ b := by
  fin_cases a <;> fin_cases b <;> decide

/-! ## Proposition 5.1 -/

/-- G1-8: Tumanov Proposition 5.1. -/
theorem proof : G1_8 := by
  intro X lam hX _hnc _hst hD hzero
  obtain ⟨k0, hk0⟩ := hzero
  by_cases hA : ∃ k, centroidCoordinate X k = 0 ∧
      ∀ l, l ≠ k → centroidCoordinate X l ≠ 0 ∨ lam l ≠ lam k
  · obtain ⟨k, hk, hother⟩ := hA
    exact equator_of_axis X lam hX hD k hk hother
  · simp only [not_exists, not_and, not_forall, not_or, not_not] at hA
    obtain ⟨l0, hl0, hcl0, hlam0⟩ := hA k0 hk0
    obtain ⟨m, hmk, hml⟩ := exists_third k0 l0
    by_cases hm : centroidCoordinate X m = 0
    · exfalso
      obtain ⟨l', hl', hcl', hlam'⟩ := hA m hm
      have hlm : lam m = lam k0 := by
        rcases fin3_cases (Ne.symm hl0) (Ne.symm hmk) (Ne.symm hml) l' with rfl | rfl | rfl
        · exact hlam'.symm
        · exact hlam'.symm.trans hlam0
        · exact absurd rfl hl'
      have hall : ∀ j, lam j = lam k0 ∧ centroidCoordinate X j = 0 := by
        intro j
        rcases fin3_cases (Ne.symm hl0) (Ne.symm hmk) (Ne.symm hml) j with rfl | rfl | rfl
        · exact ⟨rfl, hk0⟩
        · exact ⟨hlam0, hcl0⟩
        · exact ⟨hlm, hm⟩
      exact false_of_isotropic X lam hD (fun j => (hall j).2)
        ((hall 1).1.trans (hall 0).1.symm) ((hall 2).1.trans (hall 0).1.symm)
    · exact equator_of_double X lam hX hD (Ne.symm hl0) (Ne.symm hmk) (Ne.symm hml) hk0 hcl0
        hlam0 hm

end FivePointEnergy.Tasks.G1.Task_G1_8
