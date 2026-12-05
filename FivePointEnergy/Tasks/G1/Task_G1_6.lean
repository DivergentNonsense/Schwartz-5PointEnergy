module

public import FivePointEnergy.TaskStatements.G1
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # G1-6: Tumanov's Case 0 (Tumanov v2, §4)

Delivery for `FivePointEnergy.Tasks.G1.Task_G1_6.proof`, target path
`FivePointEnergy/Tasks/G1/Task_G1_6.lean`.

Write `x_{ik}` for the coordinates of the five points, `α_i = alpha X i`, `λ_k` for the
diagonal entries and `m_k` for the centroid coordinates, all `m_k ≠ 0`.

* The balance equations give `d_{ik} = α_i − λ_k ≠ 0` and `x_{ik} = m_k / d_{ik}`. The column
  sums give `Σ_i 1/d_{ik} = 1`, the unit rows give `Σ_k m_k² / d_{ik}² = 1`.
* The `α_i` are distinct, since equal `α` give equal rows. The `λ_k` are distinct, since equal
  `λ` give proportional columns, against the orthogonality of the columns.
* The `5 × 5` matrix with columns `d_{ik}^{-2}` (`k = 0, 1, 2`), `1` and `α_i` has the nonzero
  vector `(m_0², m_1², m_2², −1, 0)` in its kernel, so it has a nonzero left kernel vector `w`.
* The left kernel is zero. Put `P(t) = Σ_i w_i Π_{j ≠ i} (α_j − t)`. The two relations
  `Σ w_i = Σ w_i α_i = 0` make `P` quadratic. At `t = λ_k` one has
  `P + P' = Π_i d_{ik} · (Σ_i w_i / d_{ik}² + (1 − Σ_i 1/d_{ik}) Σ_i w_i / d_{ik}) = 0`, so the
  quadratic `P + P'` has the three distinct roots `λ_k`. Hence `P = 0`, and `P(α_i) = 0` gives
  `w_i = 0`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FivePointEnergy.Tasks.G1.Task_G1_6

open FivePointEnergy.TaskStatements.G1

/-! ### The numerator `P(t) = Σ_i w_i Π_{j ≠ i} (α_j − t)` -/

/-- `P(t) = Σ_i w_i Π_{j ≠ i} (α_j − t)`. -/
def numer (α w : Fin 5 → ℝ) (t : ℝ) : ℝ :=
  w 0 * ((α 1 - t) * (α 2 - t) * (α 3 - t) * (α 4 - t)) +
  w 1 * ((α 0 - t) * (α 2 - t) * (α 3 - t) * (α 4 - t)) +
  w 2 * ((α 0 - t) * (α 1 - t) * (α 3 - t) * (α 4 - t)) +
  w 3 * ((α 0 - t) * (α 1 - t) * (α 2 - t) * (α 4 - t)) +
  w 4 * ((α 0 - t) * (α 1 - t) * (α 2 - t) * (α 3 - t))

/-- The derivative of `numer` in `t`. -/
def numerDeriv (α w : Fin 5 → ℝ) (t : ℝ) : ℝ :=
  -(w 0 * ((α 2 - t) * (α 3 - t) * (α 4 - t) + (α 1 - t) * (α 3 - t) * (α 4 - t) +
      (α 1 - t) * (α 2 - t) * (α 4 - t) + (α 1 - t) * (α 2 - t) * (α 3 - t)) +
    w 1 * ((α 2 - t) * (α 3 - t) * (α 4 - t) + (α 0 - t) * (α 3 - t) * (α 4 - t) +
      (α 0 - t) * (α 2 - t) * (α 4 - t) + (α 0 - t) * (α 2 - t) * (α 3 - t)) +
    w 2 * ((α 1 - t) * (α 3 - t) * (α 4 - t) + (α 0 - t) * (α 3 - t) * (α 4 - t) +
      (α 0 - t) * (α 1 - t) * (α 4 - t) + (α 0 - t) * (α 1 - t) * (α 3 - t)) +
    w 3 * ((α 1 - t) * (α 2 - t) * (α 4 - t) + (α 0 - t) * (α 2 - t) * (α 4 - t) +
      (α 0 - t) * (α 1 - t) * (α 4 - t) + (α 0 - t) * (α 1 - t) * (α 2 - t)) +
    w 4 * ((α 1 - t) * (α 2 - t) * (α 3 - t) + (α 0 - t) * (α 2 - t) * (α 3 - t) +
      (α 0 - t) * (α 1 - t) * (α 3 - t) + (α 0 - t) * (α 1 - t) * (α 2 - t)))

/-- With `Σ w_i = Σ w_i α_i = 0` the numerator is the quadratic through its value at `0`, its
slope at `0` and its value at `1`. -/
theorem numer_quadratic {α w : Fin 5 → ℝ} (hb : w 0 + w 1 + w 2 + w 3 + w 4 = 0)
    (hc : w 0 * α 0 + w 1 * α 1 + w 2 * α 2 + w 3 * α 3 + w 4 * α 4 = 0) (t : ℝ) :
    numer α w t = (numer α w 1 - numer α w 0 - numerDeriv α w 0) * t ^ 2 +
      numerDeriv α w 0 * t + numer α w 0 := by
  simp only [numer, numerDeriv]
  linear_combination
    (t ^ 4 - t ^ 2 - (α 0 + α 1 + α 2 + α 3 + α 4) * (t ^ 3 - t ^ 2)) * hb + (t ^ 3 - t ^ 2) * hc

theorem numerDeriv_linear {α w : Fin 5 → ℝ} (hb : w 0 + w 1 + w 2 + w 3 + w 4 = 0)
    (hc : w 0 * α 0 + w 1 * α 1 + w 2 * α 2 + w 3 * α 3 + w 4 * α 4 = 0) (t : ℝ) :
    numerDeriv α w t = 2 * (numer α w 1 - numer α w 0 - numerDeriv α w 0) * t +
      numerDeriv α w 0 := by
  simp only [numer, numerDeriv]
  linear_combination
    (4 * t ^ 3 - 2 * t - (α 0 + α 1 + α 2 + α 3 + α 4) * (3 * t ^ 2 - 2 * t)) * hb +
      (3 * t ^ 2 - 2 * t) * hc

/-- Off the nodes, `P + P' = Π_i d_i · (Σ_i w_i / d_i² + (1 − Σ_i 1/d_i) Σ_i w_i / d_i)` with
`d_i = α_i − t`. -/
theorem numer_add_deriv {α w : Fin 5 → ℝ} {t : ℝ} (hd : ∀ i, α i - t ≠ 0) :
    numer α w t + numerDeriv α w t =
      (∏ i, (α i - t)) * ((∑ i, w i / (α i - t) ^ 2) +
        (1 - ∑ i, 1 / (α i - t)) * ∑ i, w i / (α i - t)) := by
  have h0 := hd 0
  have h1 := hd 1
  have h2 := hd 2
  have h3 := hd 3
  have h4 := hd 4
  simp only [numer, numerDeriv, Fin.prod_univ_five, Fin.sum_univ_five]
  field_simp
  ring

/-- `P` vanishes identically only when every `w_i` does. -/
theorem eq_zero_of_numer {α w : Fin 5 → ℝ} (hα : Function.Injective α)
    (hP : ∀ t, numer α w t = 0) (i : Fin 5) : w i = 0 := by
  have h := hP (α i)
  fin_cases i <;>
    simp only [numer, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sub_self, mul_zero, zero_mul,
      add_zero, zero_add] at h <;>
    refine (mul_eq_zero.mp h).resolve_right ?_ <;>
    simp [sub_eq_zero, hα.eq_iff]

/-! ### The left kernel -/

/-- The `5 × 5` matrix with columns `(α_i − λ_k)^{-2}`, `1`, `α_i` has trivial left kernel. -/
theorem leftKernel_trivial {α : Fin 5 → ℝ} {lam : Fin 3 → ℝ} {w : Fin 5 → ℝ}
    (hα : Function.Injective α) (hlam : Function.Injective lam)
    (hd : ∀ i k, α i - lam k ≠ 0)
    (hH : ∀ k, ∑ i, 1 / (α i - lam k) = 1)
    (hG : ∀ k, ∑ i, w i / (α i - lam k) ^ 2 = 0)
    (hb : ∑ i, w i = 0) (hc : ∑ i, w i * α i = 0) : w = 0 := by
  rw [Fin.sum_univ_five] at hb hc
  obtain ⟨c0, hc0⟩ : ∃ c, c = numer α w 0 := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ c, c = numerDeriv α w 0 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c, c = numer α w 1 - numer α w 0 - numerDeriv α w 0 := ⟨_, rfl⟩
  have hq : ∀ t, numer α w t = c2 * t ^ 2 + c1 * t + c0 := fun t => by
    rw [hc0, hc1, hc2]
    exact numer_quadratic hb hc t
  have hq' : ∀ t, numerDeriv α w t = 2 * c2 * t + c1 := fun t => by
    rw [hc1, hc2]
    exact numerDeriv_linear hb hc t
  -- `P + P'` vanishes at the three `λ_k`.
  have hT : ∀ k, c2 * lam k ^ 2 + (2 * c2 + c1) * lam k + (c1 + c0) = 0 := by
    intro k
    have h := numer_add_deriv (w := w) (fun i => hd i k)
    rw [hG k, hH k, hq, hq'] at h
    linear_combination h
  have l01 : lam 0 - lam 1 ≠ 0 := sub_ne_zero.2 (hlam.ne (by decide))
  have l12 : lam 1 - lam 2 ≠ 0 := sub_ne_zero.2 (hlam.ne (by decide))
  have l02 : lam 0 - lam 2 ≠ 0 := sub_ne_zero.2 (hlam.ne (by decide))
  have e01 : c2 * (lam 0 + lam 1) + (2 * c2 + c1) = 0 := by
    have : (lam 0 - lam 1) * (c2 * (lam 0 + lam 1) + (2 * c2 + c1)) = 0 := by
      linear_combination hT 0 - hT 1
    exact (mul_eq_zero.mp this).resolve_left l01
  have e12 : c2 * (lam 1 + lam 2) + (2 * c2 + c1) = 0 := by
    have : (lam 1 - lam 2) * (c2 * (lam 1 + lam 2) + (2 * c2 + c1)) = 0 := by
      linear_combination hT 1 - hT 2
    exact (mul_eq_zero.mp this).resolve_left l12
  have hc2z : c2 = 0 := by
    have : (lam 0 - lam 2) * c2 = 0 := by linear_combination e01 - e12
    exact (mul_eq_zero.mp this).resolve_left l02
  have hc1z : c1 = 0 := by
    rw [hc2z] at e01
    linarith
  have hc0z : c0 = 0 := by
    have := hT 0
    rw [hc2z, hc1z] at this
    linarith
  funext i
  exact eq_zero_of_numer hα (fun t => by rw [hq, hc2z, hc1z, hc0z]; ring) i

/-! ### Case 0 for real data -/

/-- Case 0 in coordinates: five distinct unit rows `x_i` with orthogonal columns of squared
lengths `λ_k > 0`, balance equations `(α_i − λ_k) x_{ik} = m_k` and nonzero column sums `m_k`
do not exist. -/
theorem case0_false (x : Fin 5 → Fin 3 → ℝ) (α : Fin 5 → ℝ) (lam m : Fin 3 → ℝ)
    (hrow : ∀ i, ∑ k, x i k ^ 2 = 1)
    (hinj : ∀ i j, (∀ k, x i k = x j k) → i = j)
    (hpos : ∀ k, 0 < lam k)
    (hcol : ∀ k l, (∑ i, x i k * x i l) = if k = l then lam k else 0)
    (hbal : ∀ i k, (α i - lam k) * x i k = m k)
    (hm : ∀ k, ∑ i, x i k = m k)
    (hm0 : ∀ k, m k ≠ 0) : False := by
  have hd : ∀ i k, α i - lam k ≠ 0 := by
    intro i k h
    have := hbal i k
    rw [h, zero_mul] at this
    exact hm0 k this.symm
  have hx : ∀ i k, x i k = m k / (α i - lam k) := fun i k => by
    rw [eq_div_iff (hd i k), mul_comm]
    exact hbal i k
  -- The column sums: `Σ_i 1 / d_{ik} = 1`.
  have hH : ∀ k, ∑ i, 1 / (α i - lam k) = 1 := by
    intro k
    have h' : m k * ∑ i, 1 / (α i - lam k) = m k * 1 := by
      calc m k * ∑ i, 1 / (α i - lam k) = ∑ i, x i k := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun i _ => by rw [hx i k]; ring)
        _ = m k * 1 := by rw [hm k, mul_one]
    exact mul_left_cancel₀ (hm0 k) h'
  -- Equal `α` give equal rows.
  have hα : Function.Injective α := by
    intro i j hij
    apply hinj
    intro k
    rw [hx i k, hx j k, hij]
  -- Equal `λ` give proportional columns.
  have hlam : Function.Injective lam := by
    intro k l hkl
    by_contra hne
    have h1 := hcol k l
    have h2 := hcol k k
    simp only [hne, ↓reduceIte] at h1 h2
    have hxl : ∀ i, x i l = m l / m k * x i k := by
      intro i
      rw [hx i l, hx i k, ← hkl]
      field_simp [hd i k, hm0 k]
    have h3 : ∑ i, x i k * x i l = m l / m k * ∑ i, x i k * x i k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [hxl i]; ring)
    rw [h1, h2] at h3
    exact mul_ne_zero (div_ne_zero (hm0 l) (hm0 k)) (hpos k).ne' h3.symm
  -- The matrix with columns `d_{ik}^{-2}`, `1`, `α_i` is singular.
  let M : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i =>
    ![1 / (α i - lam 0) ^ 2, 1 / (α i - lam 1) ^ 2, 1 / (α i - lam 2) ^ 2, 1, α i]
  have hdet : M.det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨![m 0 ^ 2, m 1 ^ 2, m 2 ^ 2, -1, 0], fun h => ?_, ?_⟩
    · have := congrFun h 3
      simp at this
    · funext i
      have h := hrow i
      rw [Fin.sum_univ_three, hx i 0, hx i 1, hx i 2] at h
      simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.of_apply,
        Matrix.cons_val, Pi.zero_apply]
      have h0 := hd i 0
      have h1 := hd i 1
      have h2 := hd i 2
      field_simp at h ⊢
      linear_combination h
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have hcolw : ∀ j, ∑ i, w i * M i j = 0 := fun j => by
    simpa [Matrix.vecMul, dotProduct] using congrFun hw j
  apply hw0
  refine leftKernel_trivial hα hlam hd hH (fun k => ?_) ?_ ?_
  · fin_cases k
    · simpa [M, div_eq_mul_inv] using hcolw 0
    · simpa [M, div_eq_mul_inv] using hcolw 1
    · simpa [M, div_eq_mul_inv] using hcolw 2
  · simpa [M] using hcolw 3
  · simpa [M] using hcolw 4

/-! ### The delivery -/

/-- G1-6: Tumanov's Case 0 does not occur. -/
theorem proof : FivePointEnergy.TaskStatements.G1.G1_6 := by
  intro X lam hX hD hm0
  refine case0_false (fun i k => (X i : E3) k) (alpha X) lam (centroidCoordinate X)
    (fun i => ?_) (fun i j h => hX (Subtype.ext (PiLp.ext h))) hD.positive hD.columns
    hD.balance (fun k => rfl) hm0
  have h := SphericalGeometry.sphere_norm (X i)
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
  simpa [Real.norm_eq_abs, sq_abs] using h

end FivePointEnergy.Tasks.G1.Task_G1_6
