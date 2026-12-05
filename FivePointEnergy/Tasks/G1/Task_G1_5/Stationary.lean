module

public import FivePointEnergy.TaskStatements.G1
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators InnerProductSpace

namespace FivePointEnergy.Tasks.G1.Task_G1_5.Stationary

open FivePointEnergy.TaskStatements.G1

noncomputable section

/-- The sum over all ordered pairs with the constant diagonal included. -/
@[expose] public def orderedEnergy {n : ℕ} (X : Config n) : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n, (1 + ⟪(X a : E3), (X b : E3)⟫_ℝ) ^ 2

public theorem orderedEnergy_eq {n : ℕ} (X : Config n) :
    orderedEnergy X = 2 * tumanovEnergy X + 4 * n := by
  let f (a b : Fin n) : ℝ :=
    if a < b then (1 + ⟪(X a : E3), (X b : E3)⟫_ℝ) ^ 2 else 0
  have hterm (a b : Fin n) : (1 + ⟪(X a : E3), (X b : E3)⟫_ℝ) ^ 2 =
      f a b + f b a + if a = b then 4 else 0 := by
    rcases lt_trichotomy a b with hab | rfl | hba
    · simp [f, hab, not_lt_of_ge hab.le, hab.ne]
    · simp [f]
      norm_num
    · simp [f, hba, not_lt_of_ge hba.le, hba.ne', real_inner_comm (X a : E3) (X b : E3)]
  have hdiag : (∑ a : Fin n, ∑ b : Fin n, if a = b then (4 : ℝ) else 0) = 4 * n := by
    simp [mul_comm]
  have hswap : (∑ a : Fin n, ∑ b : Fin n, f b a) = ∑ a : Fin n, ∑ b : Fin n, f a b := by
    rw [Finset.sum_comm]
  unfold orderedEnergy
  simp only [hterm, Finset.sum_add_distrib, hdiag, hswap]
  change tumanovEnergy X + tumanovEnergy X + 4 * n = _
  rw [two_mul]

private def variationScale (v : E3) (t : ℝ) : ℝ := (Real.sqrt (1 + t ^ 2 * ‖v‖ ^ 2))⁻¹

/-- Normalizing the tangent line through a point on the sphere preserves unit length. -/
private def curve (p : UnitSphere) (v : E3) (hv : ⟪(p : E3), v⟫_ℝ = 0) (t : ℝ) :
    UnitSphere :=
  ⟨variationScale v t • ((p : E3) + t • v), by
    have hpos : 0 < 1 + t ^ 2 * ‖v‖ ^ 2 := by positivity
    have hn : ‖(p : E3) + t • v‖ = Real.sqrt (1 + t ^ 2 * ‖v‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg ((p : E3) + t • v)), norm_add_sq_real,
        SphericalGeometry.sphere_norm, real_inner_smul_right, hv, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
      ring_nf
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, hn]
    rw [variationScale, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hpos)⟩

@[simp] private theorem curve_zero (p : UnitSphere) (v : E3) (hv : ⟪(p : E3), v⟫_ℝ = 0) :
    curve p v hv 0 = p := by
  apply Subtype.ext
  simp [curve, variationScale]

private theorem curve_deriv (p : UnitSphere) (v : E3) (hv : ⟪(p : E3), v⟫_ℝ = 0) :
    HasDerivAt (fun t => (curve p v hv t : E3)) v 0 := by
  have hd₀ : HasDerivAt (fun t : ℝ => 1 + t ^ 2 * ‖v‖ ^ 2) 0 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖v‖ ^ 2)).const_add 1
  have hd₁ : HasDerivAt (variationScale v) 0 0 := by
    change HasDerivAt (fun t : ℝ => (Real.sqrt (1 + t ^ 2 * ‖v‖ ^ 2))⁻¹) 0 0
    convert! (hd₀.sqrt (by norm_num)).inv (by norm_num) using 1
    norm_num
  have hd₂ : HasDerivAt (fun t : ℝ => (p : E3) + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (p : E3)
  change HasDerivAt (variationScale v • fun t : ℝ => (p : E3) + t • v) v 0
  convert! hd₁.smul hd₂ using 1
  simp [variationScale]

private def vary (X : Config 5) (i : Fin 5) (v : E3) (hv : ⟪(X i : E3), v⟫_ℝ = 0)
    (t : ℝ) : Config 5 := Function.update X i (curve (X i) v hv t)

@[simp] private theorem vary_zero (X : Config 5) (i : Fin 5) (v : E3)
    (hv : ⟪(X i : E3), v⟫_ℝ = 0) : vary X i v hv 0 = X := by
  simp [vary]

private theorem vary_deriv (X : Config 5) (i j : Fin 5) (v : E3)
    (hv : ⟪(X i : E3), v⟫_ℝ = 0) :
    HasDerivAt (fun t => (vary X i v hv t j : E3)) (if j = i then v else 0) 0 := by
  by_cases h : j = i
  · subst j
    simpa [vary] using curve_deriv (X i) v hv
  · simpa [vary, Function.update_of_ne h, h] using hasDerivAt_const (0 : ℝ) (X j : E3)

private theorem tangent_sum_eq_zero {X : Config 5} (h : TumanovMinimizer X) (i : Fin 5)
    (v : E3) (hv : ⟪(X i : E3), v⟫_ℝ = 0) :
    (∑ j : Fin 5, (1 + ⟪(X i : E3), (X j : E3)⟫_ℝ) * ⟪v, (X j : E3)⟫_ℝ) = 0 := by
  let w (j : Fin 5) : E3 := if j = i then v else 0
  let f (j : Fin 5) : ℝ := (1 + ⟪(X i : E3), (X j : E3)⟫_ℝ) * ⟪v, (X j : E3)⟫_ℝ
  let d (a b : Fin 5) : ℝ :=
    2 * (1 + ⟪(X a : E3), (X b : E3)⟫_ℝ) *
      (⟪(X a : E3), w b⟫_ℝ + ⟪w a, (X b : E3)⟫_ℝ)
  have hderiv : HasDerivAt (fun t => orderedEnergy (vary X i v hv t))
      (∑ a : Fin 5, ∑ b : Fin 5, d a b) 0 := by
    unfold orderedEnergy
    apply HasDerivAt.fun_sum
    intro a ha
    apply HasDerivAt.fun_sum
    intro b hb
    have hab : HasDerivAt (fun t => ⟪(vary X i v hv t a : E3), (vary X i v hv t b : E3)⟫_ℝ)
        (⟪(X a : E3), w b⟫_ℝ + ⟪w a, (X b : E3)⟫_ℝ) 0 := by
      convert! (vary_deriv X i a v hv).inner ℝ (vary_deriv X i b v hv) using 1
      simp [w]
    convert (hab.const_add 1).pow 2 using 1
    simp [d]
  have hmin : IsLocalMin (fun t => orderedEnergy (vary X i v hv t)) 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    change orderedEnergy (vary X i v hv 0) ≤ orderedEnergy (vary X i v hv t)
    rw [vary_zero, orderedEnergy_eq (n := 5), orderedEnergy_eq (n := 5)]
    linarith only [h (vary X i v hv t)]
  have hzero := hmin.hasDerivAt_eq_zero hderiv
  have hterm (a b : Fin 5) : d a b =
      (if b = i then 2 * f a else 0) + (if a = i then 2 * f b else 0) := by
    have hfirst : (2 * (1 + ⟪(X a : E3), (X b : E3)⟫_ℝ) * ⟪(X a : E3), w b⟫_ℝ) =
        if b = i then 2 * f a else 0 := by
      by_cases hb : b = i
      · subst b
        simp [w, f, real_inner_comm (X a : E3) (X i : E3), real_inner_comm (X a : E3) v,
          mul_assoc]
      · simp [w, hb]
    have hsecond : (2 * (1 + ⟪(X a : E3), (X b : E3)⟫_ℝ) * ⟪w a, (X b : E3)⟫_ℝ) =
        if a = i then 2 * f b else 0 := by
      by_cases ha : a = i
      · subst a
        simp [w, f, mul_assoc]
      · simp [w, ha]
    dsimp only [d]
    rw [mul_add, hfirst, hsecond]
  have hsum₁ : (∑ a : Fin 5, ∑ b : Fin 5, if b = i then 2 * f a else 0) =
      2 * ∑ a : Fin 5, f a := by
    simp [Finset.mul_sum]
  have hsum₂ : (∑ a : Fin 5, ∑ b : Fin 5, if a = i then 2 * f b else 0) =
      2 * ∑ b : Fin 5, f b := by
    rw [Finset.sum_comm]
    exact hsum₁
  simp only [hterm, Finset.sum_add_distrib, hsum₁, hsum₂] at hzero
  change (∑ j : Fin 5, f j) = 0
  linarith only [hzero]

/-- At a Tumanov minimizer, the force projected onto each sphere tangent plane vanishes. -/
public theorem of_minimizer {X : Config 5} (h : TumanovMinimizer X) :
    TaskStatements.G1.Stationary X := by
  intro i
  let p : E3 := X i
  let b (j : Fin 5) := ⟪p, (X j : E3)⟫_ℝ
  let F : E3 := ∑ j : Fin 5, (1 + b j) • ((X j : E3) - b j • p)
  have hp : ⟪p, p⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq]
    simp [p]
  have hF : ⟪p, F⟫_ℝ = 0 := by
    simp only [F, inner_sum, real_inner_smul_right, inner_sub_right, hp, mul_one]
    exact Finset.sum_eq_zero fun j hj => by change (1 + b j) * (b j - b j) = 0; ring
  have hFp : ⟪F, p⟫_ℝ = 0 := by rwa [real_inner_comm]
  have hsum := tangent_sum_eq_zero h i F hF
  have hnorm : ⟪F, F⟫_ℝ = 0 := by
    calc
      ⟪F, F⟫_ℝ = ⟪F, ∑ j : Fin 5, (1 + b j) • ((X j : E3) - b j • p)⟫_ℝ := rfl
      _ = 0 := by
        simpa only [inner_sum, real_inner_smul_right, inner_sub_right, hFp, mul_zero, sub_zero, b, p]
          using hsum
  change F = 0
  exact inner_self_eq_zero.mp hnorm

end

end FivePointEnergy.Tasks.G1.Task_G1_5.Stationary
