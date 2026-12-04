module

public import SphericalGeometry.Projection.Backend.Stereographic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Tactic.Module

/-! # Identification with the standard stereographic chart

Translation by the tangent point identifies the CSSG plane with the orthogonal
complement used by mathlib. All topological constructions are confined here.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace SphericalGeometry

/-- Translation of the tangent plane into the orthogonal complement of the pole. -/
def tangentPlaneCoordinate (A : UnitSphere) (Y : TangentPlane A) :
    (ℝ ∙ (-(A : E3)))ᗮ :=
  ⟨(Y : E3) - (A : E3), by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp only [inner_neg_left, inner_sub_right, Y.property,
      real_inner_self_eq_norm_sq, sphere_norm]
    norm_num⟩

/-- The inverse chart supplies an actual sphere point distinct from the pole. -/
def tangentStereographicInverse (A : UnitSphere) (Y : TangentPlane A) :
    StereographicDomain A :=
  ⟨stereoInvFun (show ‖-(A : E3)‖ = 1 by simp) (tangentPlaneCoordinate A Y),
    stereoInvFun_ne_north_pole _ _⟩

/-- Orthogonal projection onto the translated tangent plane. -/
theorem orthogonalProjection_antipode (A X : UnitSphere) :
    ((ℝ ∙ (-(A : E3)))ᗮ.orthogonalProjectionOnto (X : E3) : E3) =
      (X : E3) - ⟪(A : E3), (X : E3)⟫_ℝ • (A : E3) := by
  rw [← Submodule.starProjection_apply, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_unit_singleton ℝ (show ‖-(A : E3)‖ = 1 by simp)]
  simp

/-- The textbook coordinates agree with the standard chart after translation. -/
theorem tangentPlaneCoordinate_projection (A : UnitSphere) (X : StereographicDomain A) :
    tangentPlaneCoordinate A (tangentStereographic A X) = stereoToFun (-(A : E3)) X.val := by
  apply Subtype.ext
  change stereographicVector A X.val - (A : E3) = _
  simp only [stereoToFun_apply, Submodule.coe_smul_of_tower, innerSL_apply_apply,
    inner_neg_left, sub_neg_eq_add, orthogonalProjection_antipode]
  unfold stereographicVector
  have hd := (stereographic_den_pos A X.val X.property).ne'
  match_scalars <;> field_simp
  ring

@[simp] theorem tangentPlaneCoordinate_inverse (A : UnitSphere) (Y : TangentPlane A) :
    stereoToFun (-(A : E3)) (tangentStereographicInverse A Y).val =
      tangentPlaneCoordinate A Y := stereo_right_inv (show ‖-(A : E3)‖ = 1 by simp) _

@[simp] theorem tangentStereographic_inverse_left (A : UnitSphere) (X : StereographicDomain A) :
    tangentStereographicInverse A (tangentStereographic A X) = X := by
  apply Subtype.ext
  change stereoInvFun (show ‖-(A : E3)‖ = 1 by simp) (tangentPlaneCoordinate A (tangentStereographic A X)) = X.val
  rw [tangentPlaneCoordinate_projection]
  apply stereo_left_inv
  intro h
  exact X.property (Subtype.ext h)

@[simp] theorem tangentStereographic_inverse_right (A : UnitSphere) (Y : TangentPlane A) :
    tangentStereographic A (tangentStereographicInverse A Y) = Y := by
  have h := tangentPlaneCoordinate_projection A (tangentStereographicInverse A Y)
  rw [tangentPlaneCoordinate_inverse] at h
  have h' := congrArg Subtype.val h
  apply Subtype.ext
  exact (sub_left_inj).mp h'

/-- CSSG projection is a bijection with its actual affine tangent plane. -/
def tangentStereographicEquiv (A : UnitSphere) : StereographicDomain A ≃ TangentPlane A where
  toFun := tangentStereographic A
  invFun := tangentStereographicInverse A
  left_inv := tangentStereographic_inverse_left A
  right_inv := tangentStereographic_inverse_right A

/-- Explicit inverse in translated tangent coordinates, with positive denominator. -/
theorem tangentStereographicInverse_formula (A : UnitSphere) (Y : TangentPlane A) :
    ((tangentStereographicInverse A Y).val : E3) =
      (‖(Y : E3) - (A : E3)‖ ^ 2 + 4)⁻¹ •
        ((4 - ‖(Y : E3) - (A : E3)‖ ^ 2) • (A : E3) +
          (4 : ℝ) • ((Y : E3) - (A : E3))) := by
  change stereoInvFunAux (-(A : E3)) ((Y : E3) - (A : E3)) = _
  rw [stereoInvFunAux_apply]
  module

theorem continuous_tangentStereographic (A : UnitSphere) : Continuous (tangentStereographic A) := by
  apply Continuous.subtype_mk
  have hc : Continuous (fun X : StereographicDomain A => (X.val : E3)) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact ((continuous_const.div (continuous_const.add (continuous_const.inner hc))
    (fun X => (stereographic_den_pos A X.val X.property).ne')).smul
    (continuous_const.add hc)).sub continuous_const

theorem continuous_tangentStereographicInverse (A : UnitSphere) :
    Continuous (tangentStereographicInverse A) := by
  apply Continuous.subtype_mk
  apply (continuous_stereoInvFun (show ‖-(A : E3)‖ = 1 by simp)).comp
  exact (continuous_subtype_val.sub continuous_const).subtype_mk _

/-- The coordinate identification is a homeomorphism, including its actual inverse. -/
def tangentStereographicHomeomorph (A : UnitSphere) : StereographicDomain A ≃ₜ TangentPlane A where
  toEquiv := tangentStereographicEquiv A
  continuous_toFun := continuous_tangentStereographic A
  continuous_invFun := continuous_tangentStereographicInverse A

end SphericalGeometry
