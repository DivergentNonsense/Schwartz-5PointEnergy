module

public import SphericalGeometry.Foundation.Model
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-! # Angular distance, orthogonal transformations, and cross products -/

@[expose] public section

noncomputable section

open scoped InnerProductSpace NNReal
open InnerProductGeometry

namespace SphericalGeometry

/-- Angular distance on the unit sphere, distinct from inherited chordal `dist`. -/
def sdist (p q : UnitSphere) : ℝ := angle (p : E3) (q : E3)

theorem sdist_eq_arccos (p q : UnitSphere) :
    sdist p q = Real.arccos ⟪(p : E3), (q : E3)⟫_ℝ := by
  simp [sdist, angle]

theorem sdist_nonneg (p q : UnitSphere) : 0 ≤ sdist p q :=
  angle_nonneg _ _

theorem sdist_le_pi (p q : UnitSphere) : sdist p q ≤ Real.pi :=
  angle_le_pi _ _

theorem sdist_comm (p q : UnitSphere) : sdist p q = sdist q p :=
  angle_comm _ _

@[simp] theorem sdist_self (p : UnitSphere) : sdist p p = 0 :=
  angle_self (unitSphere_ne_zero p)

theorem sdist_triangle (p q r : UnitSphere) : sdist p r ≤ sdist p q + sdist q r :=
  InnerProductGeometry.angle_le_angle_add_angle _ _ _

theorem cos_sdist (p q : UnitSphere) :
    Real.cos (sdist p q) = ⟪(p : E3), (q : E3)⟫_ℝ := by
  simp [sdist, cos_angle]

/-- The chord-angle identity for any two unit vectors in a real inner product space. -/
theorem norm_sub_eq_two_mul_sin_half_angle {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (x y : V) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x - y‖ = 2 * Real.sin (angle x y / 2) := by
  have hc : Real.cos (angle x y) = ⟪x, y⟫_ℝ := by simp [cos_angle, hx, hy]
  have hs : 0 ≤ Real.sin (angle x y / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg (angle_nonneg x y) (by norm_num))
      (by linarith [angle_le_pi x y, Real.pi_pos])
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) hs)).mp
  rw [norm_sub_sq_real, hx, hy]
  have ht := Real.sin_sq_eq_half_sub (angle x y / 2)
  have ht' : 2 * (angle x y / 2) = angle x y := by ring
  rw [ht'] at ht
  nlinarith

theorem sdist_eq_zero_iff (p q : UnitSphere) : sdist p q = 0 ↔ p = q := by
  constructor
  · intro h
    apply Subtype.ext
    exact eq_of_angle_eq_zero_of_norm_eq h (by simp)
  · rintro rfl
    exact sdist_self p

@[simp] theorem sdist_antipode_right (p q : UnitSphere) :
    sdist p (antipode q) = Real.pi - sdist p q :=
  angle_neg_right _ _

@[simp] theorem sdist_antipode_left (p q : UnitSphere) :
    sdist (antipode p) q = Real.pi - sdist p q :=
  angle_neg_left _ _

@[simp] theorem sdist_antipode_antipode (p q : UnitSphere) :
    sdist (antipode p) (antipode q) = sdist p q :=
  angle_neg_neg _ _

@[simp] theorem sdist_self_antipode (p : UnitSphere) :
    sdist p (antipode p) = Real.pi := by
  simp

theorem sdist_eq_pi_iff (p q : UnitSphere) :
    sdist p q = Real.pi ↔ p = antipode q := by
  rw [← sdist_eq_zero_iff, sdist_antipode_right]
  rw [sub_eq_zero]
  exact eq_comm

theorem sdist_orthogonal (Q : E3 ≃ₗᵢ[ℝ] E3) (p q : UnitSphere) :
    sdist (sphereOrthogonal Q p) (sphereOrthogonal Q q) = sdist p q :=
  Q.toLinearIsometry.angle_map _ _

/-- Equality in the angular triangle inequality, including antipodal endpoints. -/
theorem sdist_eq_add_iff (p q r : UnitSphere) :
    sdist p r = sdist p q + sdist q r ↔
      sdist p r = Real.pi ∨
        (q : E3) ∈ Submodule.span ℝ≥0 {(p : E3), (r : E3)} :=
  InnerProductGeometry.angle_eq_angle_add_angle_iff (unitSphere_ne_zero q)

theorem sdist_eq_add_of_mem_nonnegative_span (p q r : UnitSphere)
    (h : (q : E3) ∈ Submodule.span ℝ≥0 {(p : E3), (r : E3)}) :
    sdist p r = sdist p q + sdist q r :=
  InnerProductGeometry.angle_eq_angle_add_add_angle_add_of_mem_span
    (unitSphere_ne_zero q) h

/-- The Euclidean cross product transported to `E3`. -/
def cross (u v : E3) : E3 :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp v))

theorem norm_cross (u v : E3) :
    ‖cross u v‖ = ‖u‖ * ‖v‖ * Real.sin (angle u v) :=
  InnerProductGeometry.norm_ofLp_crossProduct u v

theorem norm_cross_unit (p q : UnitSphere) :
    ‖cross (p : E3) (q : E3)‖ = Real.sin (sdist p q) := by
  simp [norm_cross, sdist]

theorem inner_self_cross (u v : E3) : ⟪u, cross u v⟫_ℝ = 0 := by
  simp [cross, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, dot_self_cross]

theorem inner_cross_self (u v : E3) : ⟪v, cross u v⟫_ℝ = 0 := by
  simp [cross, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, dot_cross_self]

/-- Normalize a nonzero ambient vector to the unit sphere. -/
def normalizedUnit (u : E3) (hu : u ≠ 0) : UnitSphere :=
  ⟨NormedSpace.normalize u, by
    simpa only [Metric.mem_sphere, dist_zero_right] using
      (NormedSpace.norm_normalize_eq_one_iff.mpr hu)⟩

@[simp] theorem coe_normalizedUnit (u : E3) (hu : u ≠ 0) :
    (normalizedUnit u hu : E3) = ‖u‖⁻¹ • u := rfl

/-- A pair of orthogonal unit vectors, used to parametrize a great circle. -/
structure OrthonormalFrame where
  u : E3
  v : E3
  norm_u : ‖u‖ = 1
  norm_v : ‖v‖ = 1
  inner_uv : ⟪u, v⟫_ℝ = 0

end SphericalGeometry

