module

public import SphericalGeometry.Arc.Basic
public import Mathlib.Tactic.Module

/-! # Minor great-circle arcs as nonnegative linear combinations -/

public section
open Set InnerProductGeometry
open scoped InnerProductSpace NNReal
namespace SphericalGeometry.ShortArc

/-- Spherical linear interpolation along the selected minor arc. -/
theorem point_eq_sine_combination {p q : UnitSphere} (A : ShortArc p q)
    (h₀ : 0 < sdist p q) (hπ : sdist p q < Real.pi) (t : ℝ) :
    (A.point t : E3) = (Real.sin (sdist p q - t) / Real.sin (sdist p q)) • (p : E3) +
      (Real.sin t / Real.sin (sdist p q)) • (q : E3) := by
  have hs := (Real.sin_pos_of_pos_of_lt_pi h₀ hπ).ne'
  have hq : (q : E3) = Real.cos (sdist p q) • (p : E3) +
      Real.sin (sdist p q) • A.frame.v := by
    rw [← A.finish, OrthonormalFrame.arc, A.start]
  have hc : Real.sin (sdist p q - t) / Real.sin (sdist p q) +
      Real.sin t / Real.sin (sdist p q) * Real.cos (sdist p q) = Real.cos t := by
    rw [Real.sin_sub]
    field_simp
    ring
  change A.frame.arc t = _
  rw [OrthonormalFrame.arc, A.start, hq, smul_add, smul_smul, smul_smul,
    ← add_assoc, ← add_smul, hc, div_mul_cancel₀ _ hs]

/-- A point is on the minor arc exactly when it is a nonnegative combination of its endpoints. -/
theorem mem_region_iff_nonnegative_combination {p q : UnitSphere} (A : ShortArc p q)
    (h₀ : 0 < sdist p q) (hπ : sdist p q < Real.pi) (x : UnitSphere) :
    x ∈ A.region ↔ ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧
      (x : E3) = s • (p : E3) + t • (q : E3) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi h₀ hπ
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨Real.sin (sdist p q - t) / Real.sin (sdist p q),
      Real.sin t / Real.sin (sdist p q), ?_, ?_, A.point_eq_sine_combination h₀ hπ t⟩
    · exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr ht.2)
        (by linarith [ht.1])) hs.le
    · exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans hπ.le)) hs.le
  · rintro ⟨s, t, hs₀, ht₀, hx⟩
    have hspan : (x : E3) ∈ Submodule.span ℝ≥0 {(p : E3), (q : E3)} := by
      rw [Submodule.mem_span_pair]
      exact ⟨⟨s, hs₀⟩, ⟨t, ht₀⟩, hx.symm⟩
    have hdist := sdist_eq_add_of_mem_nonnegative_span p x q hspan
    have ht : sdist p x ∈ Icc 0 (sdist p q) :=
      ⟨sdist_nonneg p x, by linarith [sdist_nonneg x q]⟩
    refine ⟨sdist p x, ht, ?_⟩
    have hpv : ⟪(p : E3), A.frame.v⟫_ℝ = 0 := by rw [← A.start]; exact A.frame.inner_uv
    have hq : (q : E3) = Real.cos (sdist p q) • (p : E3) +
        Real.sin (sdist p q) • A.frame.v := by
      rw [← A.finish, OrthonormalFrame.arc, A.start]
    have he : (x : E3) = (s + t * Real.cos (sdist p q)) • (p : E3) +
        (t * Real.sin (sdist p q)) • A.frame.v := by rw [hx, hq]; module
    have hc : Real.cos (sdist p x) = s + t * Real.cos (sdist p q) := by
      rw [cos_sdist, he, inner_add_right, real_inner_smul_right, real_inner_smul_right, hpv]
      simp
    have hn : (s + t * Real.cos (sdist p q)) ^ 2 +
        (t * Real.sin (sdist p q)) ^ 2 = 1 := by
      have h := congrArg (fun v : E3 => ‖v‖ ^ 2) he
      simp only [sphere_norm, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
        real_inner_smul_left, real_inner_smul_right, hpv, A.frame.norm_v, mul_one,
        sq_abs, mul_zero, add_zero] at h
      nlinarith [h]
    rw [← hc] at hn
    have hb : t * Real.sin (sdist p q) = Real.sin (sdist p x) := by
      apply (sq_eq_sq₀ (mul_nonneg ht₀ hs.le)
        (Real.sin_nonneg_of_nonneg_of_le_pi (sdist_nonneg p x) (sdist_le_pi p x))).mp
      nlinarith [Real.sin_sq_add_cos_sq (sdist p x)]
    apply Subtype.ext
    change A.frame.arc (sdist p x) = (x : E3)
    rw [OrthonormalFrame.arc, A.start, hc, ← hb, ← he]

/-- Each minor arc between points of a finite hemisphere intersection stays in that intersection. -/
theorem region_subset_finiteHalfspaces {ι : Type*} [Finite ι]
    (n : ι → E3) {p q : UnitSphere} (A : ShortArc p q)
    (h₀ : 0 < sdist p q) (hπ : sdist p q < Real.pi)
    (hp : p ∈ Region.ofFiniteHalfspaces 1 n) (hq : q ∈ Region.ofFiniteHalfspaces 1 n) :
    (A.region : Set UnitSphere) ⊆ Region.ofFiniteHalfspaces 1 n := by
  intro x hx
  obtain ⟨s, t, hs, ht, he⟩ := (A.mem_region_iff_nonnegative_combination h₀ hπ x).mp hx
  apply Region.mem_ofFiniteHalfspaces.mpr
  intro i
  rw [he, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact add_nonneg (mul_nonneg hs (Region.mem_ofFiniteHalfspaces.mp hp i))
    (mul_nonneg ht (Region.mem_ofFiniteHalfspaces.mp hq i))

end SphericalGeometry.ShortArc
