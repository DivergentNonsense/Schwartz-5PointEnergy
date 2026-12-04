module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Topology.Homeomorph.Defs

/-! # Three-dimensional spheres and their elementary transformations -/

@[expose] public section

noncomputable section

namespace SphericalGeometry

/-- The ambient real Euclidean space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The radius-`r` sphere, with its inherited Euclidean topology and distance. -/
abbrev Sphere (r : ℝ) := ↥(Metric.sphere (0 : E3) r)

/-- The unit sphere. Its inherited `dist` is chordal distance. -/
abbrev UnitSphere := Sphere 1

@[simp] theorem sphere_norm {r : ℝ} (p : Sphere r) : ‖(p : E3)‖ = r := by
  simpa only [Metric.mem_sphere, dist_zero_right] using p.property

theorem unitSphere_ne_zero (p : UnitSphere) : (p : E3) ≠ 0 := by
  intro h
  have hp := sphere_norm p
  simp [h] at hp

/-- Multiplication by a positive radius. -/
def sphereScale (r : ℝ) (hr : 0 < r) (p : UnitSphere) : Sphere r :=
  ⟨r • (p : E3), by
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos hr]⟩

/-- Division by a positive radius. -/
def sphereUnscale (r : ℝ) (hr : 0 < r) (p : Sphere r) : UnitSphere :=
  ⟨r⁻¹ • (p : E3), by
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hr.ne']⟩

@[simp] theorem coe_sphereScale (r : ℝ) (hr : 0 < r) (p : UnitSphere) :
    (sphereScale r hr p : E3) = r • (p : E3) := rfl

@[simp] theorem coe_sphereUnscale (r : ℝ) (hr : 0 < r) (p : Sphere r) :
    (sphereUnscale r hr p : E3) = r⁻¹ • (p : E3) := rfl

@[simp] theorem sphereUnscale_scale (r : ℝ) (hr : 0 < r) (p : UnitSphere) :
    sphereUnscale r hr (sphereScale r hr p) = p := by
  apply Subtype.ext
  simp [smul_smul, hr.ne']

@[simp] theorem sphereScale_unscale (r : ℝ) (hr : 0 < r) (p : Sphere r) :
    sphereScale r hr (sphereUnscale r hr p) = p := by
  apply Subtype.ext
  simp [smul_smul, hr.ne']

theorem continuous_sphereScale (r : ℝ) (hr : 0 < r) :
    Continuous (sphereScale r hr) :=
  (show Continuous (fun p : UnitSphere => r • (p : E3)) from
    (continuous_const (y := r)).smul continuous_subtype_val).subtype_mk _

theorem continuous_sphereUnscale (r : ℝ) (hr : 0 < r) :
    Continuous (sphereUnscale r hr) :=
  (show Continuous (fun p : Sphere r => r⁻¹ • (p : E3)) from
    (continuous_const (y := r⁻¹)).smul continuous_subtype_val).subtype_mk _

/-- Positive scaling identifies the unit sphere with the radius-`r` sphere. -/
def sphereScaleHomeomorph (r : ℝ) (hr : 0 < r) : UnitSphere ≃ₜ Sphere r where
  toFun := sphereScale r hr
  invFun := sphereUnscale r hr
  left_inv := sphereUnscale_scale r hr
  right_inv := sphereScale_unscale r hr
  continuous_toFun := continuous_sphereScale r hr
  continuous_invFun := continuous_sphereUnscale r hr

@[simp] theorem sphereScaleHomeomorph_apply (r : ℝ) (hr : 0 < r) (p : UnitSphere) :
    sphereScaleHomeomorph r hr p = sphereScale r hr p := rfl

/-- The action of an orthogonal linear map on a sphere. -/
def sphereOrthogonal (Q : E3 ≃ₗᵢ[ℝ] E3) {r : ℝ} (p : Sphere r) : Sphere r :=
  ⟨Q (p : E3), by simp⟩

@[simp] theorem coe_sphereOrthogonal (Q : E3 ≃ₗᵢ[ℝ] E3) {r : ℝ} (p : Sphere r) :
    (sphereOrthogonal Q p : E3) = Q (p : E3) := rfl

theorem continuous_sphereOrthogonal (Q : E3 ≃ₗᵢ[ℝ] E3) (r : ℝ) :
    Continuous (sphereOrthogonal Q : Sphere r → Sphere r) :=
  (Q.continuous.comp continuous_subtype_val).subtype_mk _

/-- An orthogonal map induces a homeomorphism of each sphere. -/
def sphereOrthogonalHomeomorph (Q : E3 ≃ₗᵢ[ℝ] E3) (r : ℝ) : Sphere r ≃ₜ Sphere r where
  toFun := sphereOrthogonal Q
  invFun := sphereOrthogonal Q.symm
  left_inv p := by apply Subtype.ext; simp
  right_inv p := by apply Subtype.ext; simp
  continuous_toFun := continuous_sphereOrthogonal Q r
  continuous_invFun := continuous_sphereOrthogonal Q.symm r

@[simp] theorem sphereOrthogonalHomeomorph_apply (Q : E3 ≃ₗᵢ[ℝ] E3)
    (r : ℝ) (p : Sphere r) :
    sphereOrthogonalHomeomorph Q r p = sphereOrthogonal Q p := rfl

@[simp] theorem sphereOrthogonal_scale (Q : E3 ≃ₗᵢ[ℝ] E3)
    (r : ℝ) (hr : 0 < r) (p : UnitSphere) :
    sphereOrthogonal Q (sphereScale r hr p) =
      sphereScale r hr (sphereOrthogonal Q p) := by
  apply Subtype.ext
  simp

/-- The antipodal map on a sphere. -/
def antipode {r : ℝ} (p : Sphere r) : Sphere r := -p

@[simp] theorem coe_antipode {r : ℝ} (p : Sphere r) :
    (antipode p : E3) = -(p : E3) := rfl

@[simp] theorem antipode_antipode {r : ℝ} (p : Sphere r) :
    antipode (antipode p) = p := neg_neg p

theorem continuous_antipode (r : ℝ) : Continuous (antipode : Sphere r → Sphere r) :=
  continuous_neg

end SphericalGeometry
