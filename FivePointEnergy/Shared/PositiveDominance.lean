module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

@[expose] public section

open scoped BigOperators

namespace FivePointEnergy.PositiveDominance

/-- Multi-indices in a rectangular exponent grid of common cap d. -/
abbrev Index (n d : ℕ) := Fin n → Fin (d + 1)

def InUnitCube {n : ℕ} (x : Fin n → ℝ) : Prop := ∀ i, 0 ≤ x i ∧ x i ≤ 1

noncomputable def evaluate {n d : ℕ} (support : Finset (Index n d))
    (coeff : Index n d → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ a ∈ support, coeff a * ∏ i, x i ^ (a i : ℕ)

noncomputable def prefixSum {n d : ℕ} (support : Finset (Index n d))
    (coeff : Index n d → ℝ) (b : Index n d) : ℝ :=
  ∑ a ∈ support, if ∀ i, a i ≤ b i then coeff a else 0

noncomputable def weight (d : ℕ) (t : ℝ) (k : Fin (d + 1)) : ℝ :=
  if (k : ℕ) < d then t ^ (k : ℕ) - t ^ ((k : ℕ) + 1) else t ^ (k : ℕ)

private theorem weight_nonneg {d : ℕ} {t : ℝ} (ht : 0 ≤ t) (h1 : t ≤ 1)
    (k : Fin (d + 1)) : 0 ≤ weight d t k := by
  unfold weight
  split
  · rw [pow_succ]
    exact sub_nonneg.mpr (mul_le_of_le_one_right (pow_nonneg ht _) h1)
  · exact pow_nonneg ht _

private theorem sum_range_tail (t : ℝ) (j d : ℕ) (hj : j ≤ d) :
    (∑ k ∈ Finset.range d, if j ≤ k then t ^ k - t ^ (k + 1) else 0) + t ^ d = t ^ j := by
  induction d with
  | zero =>
      have h : j = 0 := Nat.eq_zero_of_le_zero hj
      simp [h]
  | succ d ih =>
      by_cases h : j ≤ d
      · have hd := ih h
        rw [Finset.sum_range_succ, ite_eq_left h]
        change _ + (t ^ d - t ^ (d + 1)) + t ^ (d + 1) = t ^ j
        linarith only [hd]
      · have hj' : j = d + 1 := by omega
        subst j
        rw [Finset.sum_eq_zero]
        · simp
        · intro k hk
          exact ite_eq_right (by have := Finset.mem_range.mp hk; omega)

private theorem weight_tail (d : ℕ) (t : ℝ) (a : Fin (d + 1)) :
    (∑ b : Fin (d + 1), if a ≤ b then weight d t b else 0) = t ^ (a : ℕ) := by
  rw [Fin.sum_univ_castSucc]
  have halast : a ≤ Fin.last d := Fin.le_last _
  have hrange :
      (∑ b : Fin d, if a ≤ b.castSucc then weight d t b.castSucc else 0) =
      ∑ b ∈ Finset.range d, if (a : ℕ) ≤ b then t ^ b - t ^ (b + 1) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl (fun b _ => by
      have hle : a ≤ b.castSucc ↔ (a : ℕ) ≤ (b : ℕ) := Iff.rfl
      simp [weight, b.isLt, hle])
  rw [hrange, ite_eq_left halast]
  simpa [weight] using sum_range_tail t (a : ℕ) d (by have := a.isLt; omega)

noncomputable def cubeWeight {n d : ℕ} (x : Fin n → ℝ) (b : Index n d) : ℝ :=
  ∏ i, weight d (x i) (b i)

private theorem cubeWeight_nonneg {n d : ℕ} {x : Fin n → ℝ} (hx : InUnitCube x)
    (b : Index n d) : 0 ≤ cubeWeight x b :=
  Finset.prod_nonneg (fun i _ => weight_nonneg (hx i).1 (hx i).2 (b i))

private theorem cubeWeight_tail {n d : ℕ} (x : Fin n → ℝ) (a : Index n d) :
    (∑ b : Index n d, if ∀ i, a i ≤ b i then cubeWeight x b else 0) =
      ∏ i, x i ^ (a i : ℕ) := by
  classical
  calc
    _ = ∑ b : Index n d, ∏ i, if a i ≤ b i then weight d (x i) (b i) else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : ∀ i, a i ≤ b i
      · simp [h, cubeWeight]
      · obtain ⟨i, hi⟩ := not_forall.mp h
        rw [ite_eq_right h]
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    _ = ∏ i, ∑ b : Fin (d + 1), if a i ≤ b then weight d (x i) b else 0 :=
      (Fintype.prod_sum (κ := fun _ : Fin n => Fin (d + 1))
        (fun i b => if a i ≤ b then weight d (x i) b else 0)).symm
    _ = _ := Finset.prod_congr rfl (fun i _ => weight_tail d (x i) (a i))

/-- Multivariate partial summation on the rectangular exponent grid. -/
theorem evaluate_eq_weighted_prefix {n d : ℕ} (support : Finset (Index n d))
    (coeff : Index n d → ℝ) (x : Fin n → ℝ) :
    evaluate support coeff x = ∑ b : Index n d, cubeWeight x b * prefixSum support coeff b := by
  classical
  calc
    evaluate support coeff x =
        ∑ a ∈ support, coeff a *
          (∑ b : Index n d, if ∀ i, a i ≤ b i then cubeWeight x b else 0) := by
      unfold evaluate
      exact Finset.sum_congr rfl (fun a _ => congrArg (coeff a * ·) (cubeWeight_tail x a).symm)
    _ = ∑ a ∈ support, ∑ b : Index n d,
        if ∀ i, a i ≤ b i then cubeWeight x b * coeff a else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun b _ => by split <;> simp_all [mul_comm])
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [prefixSum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun a _ => by split <;> simp_all)

private theorem cubeWeight_sum {n d : ℕ} (x : Fin n → ℝ) :
    (∑ b : Index n d, cubeWeight x b) = 1 := by
  simpa using cubeWeight_tail x (fun _ => (0 : Fin (d + 1)))

/-- Weak positive dominance implies nonnegativity throughout the closed unit cube. -/
theorem nonneg_of_prefix {n d : ℕ} {support : Finset (Index n d)} {coeff : Index n d → ℝ}
    {x : Fin n → ℝ} (hx : InUnitCube x)
    (h : ∀ b, 0 ≤ prefixSum support coeff b) : 0 ≤ evaluate support coeff x := by
  rw [evaluate_eq_weighted_prefix]
  exact Finset.sum_nonneg (fun b _ => mul_nonneg (cubeWeight_nonneg hx b) (h b))

/-- Positive dominance gives strict positivity, including all boundary points. -/
theorem pos_of_prefix {n d : ℕ} {support : Finset (Index n d)} {coeff : Index n d → ℝ}
    {x : Fin n → ℝ} (hx : InUnitCube x)
    (h : ∀ b, 0 < prefixSum support coeff b) : 0 < evaluate support coeff x := by
  rw [evaluate_eq_weighted_prefix]
  apply Finset.sum_pos'
  · exact fun b _ => mul_nonneg (cubeWeight_nonneg hx b) (h b).le
  · obtain ⟨b, hb⟩ : ∃ b : Index n d, 0 < cubeWeight x b := by
      by_contra! hn
      have hs := Finset.sum_nonpos (s := Finset.univ) (fun b _ => hn b)
      rw [cubeWeight_sum x] at hs
      norm_num at hs
    exact ⟨b, Finset.mem_univ b, mul_pos hb (h b)⟩

/-- Weak positive dominance is strict on the positive cube when the total coefficient is positive. -/
theorem pos_of_prefix_of_total_pos {n d : ℕ} {support : Finset (Index n d)}
    {coeff : Index n d → ℝ} {x : Fin n → ℝ} (hx : InUnitCube x)
    (hpos : ∀ i, 0 < x i) (h : ∀ b, 0 ≤ prefixSum support coeff b)
    (htotal : 0 < ∑ a ∈ support, coeff a) : 0 < evaluate support coeff x := by
  rw [evaluate_eq_weighted_prefix]
  apply Finset.sum_pos'
  · exact fun b _ => mul_nonneg (cubeWeight_nonneg hx b) (h b)
  · refine ⟨fun _ => Fin.last d, Finset.mem_univ _, mul_pos ?_ ?_⟩
    · unfold cubeWeight
      exact Finset.prod_pos (fun i _ => by simpa [weight] using pow_pos (hpos i) d)
    · simpa [prefixSum, Fin.le_last] using htotal

/-- Affine embedding of the unit cube onto one closed half in the chosen coordinate. -/
noncomputable def halfCubeMap {n : ℕ} (i : Fin n) (right : Bool) (x : Fin n → ℝ) :
    Fin n → ℝ :=
  fun j => if j = i then (x j + (if right then 1 else 0)) / 2 else x j

theorem halfCubeMap_mem {n : ℕ} (i : Fin n) (right : Bool) {x : Fin n → ℝ}
    (hx : InUnitCube x) : InUnitCube (halfCubeMap i right x) := by
  intro j
  by_cases hj : j = i
  · rw [halfCubeMap, ite_eq_left hj]
    cases right <;> simp only [Bool.false_eq_true, ↓reduceIte]
    all_goals exact ⟨by linarith [(hx j).1], by linarith [(hx j).2]⟩
  · simpa only [halfCubeMap, ite_eq_right hj] using hx j

/-- Both closed halves include the shared face. -/
theorem halfCubeMap_cover {n : ℕ} (i : Fin n) {x : Fin n → ℝ} (hx : InUnitCube x) :
    ∃ (right : Bool) (y : Fin n → ℝ), InUnitCube y ∧ halfCubeMap i right y = x := by
  let right := if x i ≤ (1 : ℝ) / 2 then false else true
  let shift : ℝ := if right then 1 else 0
  have hshift : 0 ≤ 2 * x i - shift ∧ 2 * x i - shift ≤ 1 := by
    by_cases h : x i ≤ (1 : ℝ) / 2
    · have hz : shift = 0 := by
        simp only [shift, right, ite_eq_left h, Bool.false_eq_true, ↓reduceIte]
      rw [hz]
      exact ⟨by linarith [(hx i).1], by linarith⟩
    · have ho : shift = 1 := by
        simp only [shift, right, ite_eq_right h, ↓reduceIte]
      rw [ho]
      exact ⟨by linarith [lt_of_not_ge h], by linarith [(hx i).2]⟩
  let y (j : Fin n) := if j = i then 2 * x i - shift else x j
  refine ⟨right, y, ?_, ?_⟩
  · intro j
    by_cases h : j = i
    · simpa [y, h] using hshift
    · simpa [y, h] using hx j
  · funext j
    by_cases h : j = i
    · subst j
      simp only [halfCubeMap, y, ↓reduceIte]
      change (2 * x i - shift + shift) / 2 = x i
      linarith
    · simp [halfCubeMap, y, h]

theorem nonneg_of_halves {n : ℕ} (i : Fin n) {f : (Fin n → ℝ) → ℝ}
    (h : ∀ right y, InUnitCube y → 0 ≤ f (halfCubeMap i right y))
    {x : Fin n → ℝ} (hx : InUnitCube x) : 0 ≤ f x := by
  obtain ⟨right, y, hy, rfl⟩ := halfCubeMap_cover i hx
  exact h right y hy

theorem pos_of_halves {n : ℕ} (i : Fin n) {f : (Fin n → ℝ) → ℝ}
    (h : ∀ right y, InUnitCube y → 0 < f (halfCubeMap i right y))
    {x : Fin n → ℝ} (hx : InUnitCube x) : 0 < f x := by
  obtain ⟨right, y, hy, rfl⟩ := halfCubeMap_cover i hx
  exact h right y hy
end FivePointEnergy.PositiveDominance
