module

public import SphericalGeometry.Convex.CentralProjection
public import Mathlib.Tactic.FieldSimp

/-! # Coordinates of projection from the antipode to the tangent plane

The domain excludes the actual projection pole. This file proves the positive
 denominator and the target-plane identity before defining the geometric map.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace SphericalGeometry

/-- Unit sphere with the projection pole removed. -/
abbrev StereographicDomain (A : UnitSphere) := {X : UnitSphere // X ≠ antipode A}

/-- The denominator of antipodal stereographic projection is positive on its domain. -/
theorem stereographic_den_pos (A X : UnitSphere) (hX : X ≠ antipode A) :
    0 < 1 + ⟪(A : E3), (X : E3)⟫_ℝ := by
  have hdist : sdist A X < Real.pi := by
    apply lt_of_le_of_ne (sdist_le_pi A X)
    intro h
    apply hX
    have h' : sdist X A = Real.pi := by rw [sdist_comm]; exact h
    exact (sdist_eq_pi_iff X A).mp h'
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi (sdist_nonneg A X)
    (le_refl Real.pi) hdist
  rw [Real.cos_pi, cos_sdist] at hcos
  linarith

/-- Ambient coordinate expression, used to prove the tangent-plane identity. -/
def stereographicVector (A X : UnitSphere) : E3 :=
  (2 / (1 + ⟪(A : E3), (X : E3)⟫_ℝ)) • ((A : E3) + (X : E3)) - (A : E3)

theorem inner_stereographicVector (A X : UnitSphere) (hX : X ≠ antipode A) :
    ⟪(A : E3), stereographicVector A X⟫_ℝ = 1 := by
  have hd := (stereographic_den_pos A X hX).ne'
  have hAA : ⟪(A : E3), (A : E3)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, sphere_norm]; norm_num
  simp only [stereographicVector, inner_sub_right, real_inner_smul_right,
    inner_add_right, hAA]
  field_simp
  norm_num

/-- The actual projection from `-A` onto the tangent plane at `A`. -/
def tangentStereographic (A : UnitSphere) (X : StereographicDomain A) : TangentPlane A :=
  ⟨stereographicVector A X.val, inner_stereographicVector A X.val X.property⟩

/-- Coordinate formula at the original point, including the factor two. -/
theorem stereographicVector_self (A : UnitSphere) : stereographicVector A A = (A : E3) := by
  have hAA : ⟪(A : E3), (A : E3)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, sphere_norm]; norm_num
  norm_num [stereographicVector, hAA]

/-- Projection follows the line from its pole through the original point. -/
theorem stereographicVector_add_pole (A X : UnitSphere) :
    stereographicVector A X + (A : E3) =
      (2 / (1 + ⟪(A : E3), (X : E3)⟫_ℝ)) • ((X : E3) + (A : E3)) := by
  simp [stereographicVector, add_comm]

end SphericalGeometry

