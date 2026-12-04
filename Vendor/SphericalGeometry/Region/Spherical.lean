module

public import SphericalGeometry.Region.Backend.Basic
public import SphericalGeometry.Foundation.Model
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! # Public region constructors for spheres -/

@[expose] public section

noncomputable section

namespace SphericalGeometry
namespace Region

/-- A plane section of a sphere, including degenerate and empty sections. -/
def circleSection (r : ℝ) (n : E3) (h : ℝ) : Region (Sphere r) :=
  ofClosed {p : Sphere r | inner ℝ n (p : E3) = h}
    (isClosed_eq (continuous_const.inner continuous_subtype_val) continuous_const)

/-- A closed inner-product halfspace on a sphere. -/
def halfspace (r : ℝ) (n : E3) (h : ℝ) : Region (Sphere r) :=
  ofClosed {p : Sphere r | h ≤ inner ℝ n (p : E3)}
    (isClosed_le continuous_const (continuous_const.inner continuous_subtype_val))

/-- A finite intersection of closed hemispheres. -/
def ofFiniteHalfspaces {ι : Type*} [Finite ι] (r : ℝ) (n : ι → E3) : Region (Sphere r) :=
  finiteInter fun i => halfspace r (n i) 0

@[simp] theorem mem_circleSection {r h : ℝ} {n : E3} {p : Sphere r} :
    p ∈ circleSection r n h ↔ inner ℝ n (p : E3) = h := Iff.rfl

@[simp] theorem mem_halfspace {r h : ℝ} {n : E3} {p : Sphere r} :
    p ∈ halfspace r n h ↔ h ≤ inner ℝ n (p : E3) := Iff.rfl

@[simp] theorem mem_ofFiniteHalfspaces {ι : Type*} [Finite ι] {r : ℝ}
    {n : ι → E3} {p : Sphere r} :
    p ∈ ofFiniteHalfspaces r n ↔ ∀ i, 0 ≤ inner ℝ (n i) (p : E3) := by
  change p ∈ (⋂ i, (halfspace r (n i) 0 : Set (Sphere r))) ↔ _
  simp

/-- Orthogonal image of an actual spherical region. -/
def orthogonalImage {r : ℝ} (Q : E3 ≃ₗᵢ[ℝ] E3) (R : Region (Sphere r)) :
    Region (Sphere r) := homeomorphImage (sphereOrthogonalHomeomorph Q r) R

/-- Radial image of a unit-sphere region on a positive-radius sphere. -/
def scaleImage (r : ℝ) (hr : 0 < r) (R : Region UnitSphere) : Region (Sphere r) :=
  homeomorphImage (sphereScaleHomeomorph r hr) R

@[simp] theorem coe_orthogonalImage {r : ℝ} (Q : E3 ≃ₗᵢ[ℝ] E3) (R : Region (Sphere r)) :
    (orthogonalImage Q R : Set (Sphere r)) = sphereOrthogonal Q '' (R : Set (Sphere r)) := rfl

@[simp] theorem coe_scaleImage (r : ℝ) (hr : 0 < r) (R : Region UnitSphere) :
    (scaleImage r hr R : Set (Sphere r)) = sphereScale r hr '' (R : Set UnitSphere) := rfl

end Region
end SphericalGeometry
