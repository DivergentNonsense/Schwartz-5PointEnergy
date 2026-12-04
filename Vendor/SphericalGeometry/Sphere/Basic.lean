module

public import SphericalGeometry.Foundation.Coordinates
public import SphericalGeometry.Region.Basic

/-! # Sphere circles, caps, and geographic coordinates

Geometric definitions from CSSG §4.1, pp. 75–76. Circle normals are unit vectors;
their offsets are signed Euclidean heights. Angles and coordinates are in radians.
-/

@[expose] public section
noncomputable section
open Set InnerProductGeometry
open scoped InnerProductSpace

namespace SphericalGeometry

/-- A nondegenerate plane section of a sphere of radius `r`. -/
structure SphericalCircle (r : ℝ) where
  normal : UnitSphere
  offset : ℝ
  abs_offset_lt : |offset| < r

/-- The actual region of a spherical circle. -/
def SphericalCircle.region {r : ℝ} (C : SphericalCircle r) : Region (Sphere r) :=
  Region.circleSection r C.normal C.offset

/-- A great circle is a section by a central plane. -/
def greatCircle (r : ℝ) (n : UnitSphere) : Region (Sphere r) :=
  Region.circleSection r n 0

/-- A small circle has nonzero plane offset. -/
def SphericalCircle.IsSmall {r : ℝ} (C : SphericalCircle r) : Prop := C.offset ≠ 0

/-- The closed cap on the positive side of an oriented plane. -/
def sphericalCap (r : ℝ) (n : UnitSphere) (h : ℝ) : Region (Sphere r) :=
  Region.halfspace r n h

/-- The closed hemisphere with pole `n`. -/
def hemisphere (r : ℝ) (n : UnitSphere) : Region (Sphere r) := sphericalCap r n 0

/-- A cap with angular radius `θ` and pole `n`. -/
def angularCap (r : ℝ) (n : UnitSphere) (θ : ℝ) : Region (Sphere r) :=
  sphericalCap r n (r * Real.cos θ)

@[simp] theorem mem_greatCircle {r : ℝ} (n : UnitSphere) (p : Sphere r) :
    p ∈ greatCircle r n ↔ ⟪(n : E3), (p : E3)⟫_ℝ = 0 := Iff.rfl

@[simp] theorem mem_sphericalCap {r h : ℝ} (n : UnitSphere) (p : Sphere r) :
    p ∈ sphericalCap r n h ↔ h ≤ ⟪(n : E3), (p : E3)⟫_ℝ := Iff.rfl

/-- The two closed caps cover the sphere. -/
theorem sphericalCap_union_opposite (r h : ℝ) (n : UnitSphere) :
    Region.union (sphericalCap r n h) (sphericalCap r (antipode n) (-h)) =
      Region.univ := by
  apply Region.ext
  intro p
  change (h ≤ ⟪(n : E3), (p : E3)⟫_ℝ ∨
    -h ≤ ⟪-(n : E3), (p : E3)⟫_ℝ) ↔ True
  rw [inner_neg_left]
  constructor
  · intro _; trivial
  · intro _; rcases le_total h ⟪(n : E3), (p : E3)⟫_ℝ with H | H
    · exact Or.inl H
    · exact Or.inr (neg_le_neg H)

/-- The common boundary section of the two closed caps. -/
theorem sphericalCap_inter_opposite (r h : ℝ) (n : UnitSphere) :
    Region.inter (sphericalCap r n h) (sphericalCap r (antipode n) (-h)) =
      Region.circleSection r n h := by
  apply Region.ext
  intro p
  change (h ≤ ⟪(n : E3), (p : E3)⟫_ℝ ∧
    -h ≤ ⟪-(n : E3), (p : E3)⟫_ℝ) ↔ ⟪(n : E3), (p : E3)⟫_ℝ = h
  rw [inner_neg_left, neg_le_neg_iff]
  exact ⟨fun H => le_antisymm H.2 H.1, fun H => ⟨H.ge, H.le⟩⟩

/-- The Euclidean circle center is `h • n` and its squared radius is `r²-h²`. -/
theorem circleSection_norm_sub_sq {r h : ℝ} (n : UnitSphere) (p : Sphere r)
    (hp : p ∈ Region.circleSection r n h) :
    ‖(p : E3) - h • (n : E3)‖ ^ 2 = r ^ 2 - h ^ 2 := by
  have he : ⟪(p : E3), (n : E3)⟫_ℝ = h := by
    rw [real_inner_comm]; exact hp
  rw [norm_sub_sq_real, sphere_norm, norm_smul, sphere_norm, mul_one,
    Real.norm_eq_abs, sq_abs, real_inner_smul_right, he]
  ring

/-- Tangent projection of a direction at a unit-sphere point. -/
def tangentDirection (p q : UnitSphere) : E3 :=
  (q : E3) - ⟪(p : E3), (q : E3)⟫_ℝ • (p : E3)

theorem inner_tangentDirection (p q : UnitSphere) :
    ⟪(p : E3), tangentDirection p q⟫_ℝ = 0 := by
  simp [tangentDirection, inner_sub_right, real_inner_smul_right]

/-- The spherical vertex angle at `q`, measured between tangent directions. -/
def sphericalAngle (p q s : UnitSphere) : ℝ :=
  angle (tangentDirection q p) (tangentDirection q s)

theorem sphericalAngle_mem_Icc (p q s : UnitSphere) :
    sphericalAngle p q s ∈ Icc 0 Real.pi := ⟨angle_nonneg _ _, angle_le_pi _ _⟩

/-- Longitude and latitude representatives used in CSSG §4.1. -/
def geographicDomain : Set (ℝ × ℝ) :=
  Icc (-Real.pi) Real.pi ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2)

/-- Unit-sphere geographic coordinates, including the poles. -/
def geographic (τ φ : ℝ) : E3 :=
  vec3 (Real.cos τ * Real.cos φ) (Real.sin τ * Real.cos φ) (Real.sin φ)

theorem geographic_norm (τ φ : ℝ) : ‖geographic τ φ‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
  rw [geographic, norm_sq_vec3]
  nlinarith [Real.cos_sq_add_sin_sq τ, Real.cos_sq_add_sin_sq φ,
    mul_nonneg (sq_nonneg (Real.cos φ)) (sq_nonneg (Real.sin τ))]

theorem geographic_periodic (τ φ : ℝ) : geographic (τ + 2 * Real.pi) φ = geographic τ φ := by
  simp [geographic]

@[simp] theorem geographic_north (τ : ℝ) : geographic τ (Real.pi / 2) = vec3 0 0 1 := by
  simp [geographic]

@[simp] theorem geographic_south (τ : ℝ) : geographic τ (-(Real.pi / 2)) = vec3 0 0 (-1) := by
  simp [geographic]

/-- Geographic representatives for every sphere point, with their valid ranges. -/
theorem exists_geographic (p : UnitSphere) :
    ∃ q ∈ geographicDomain, geographic q.1 q.2 = (p : E3) := by
  let z : ℂ := ⟨(p : E3) 0, (p : E3) 1⟩
  have hn := norm_sq_coordinates (p : E3)
  rw [sphere_norm] at hn
  have hz : (p : E3) 2 ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> nlinarith [sq_nonneg ((p : E3) 0), sq_nonneg ((p : E3) 1)]
  refine ⟨(z.arg, Real.arcsin ((p : E3) 2)),
    ⟨⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩,
      Real.arcsin_mem_Icc _⟩, ?_⟩
  have hr : Real.cos (Real.arcsin ((p : E3) 2)) = ‖z‖ := by
    rw [Real.cos_arcsin]
    exact unitSphere_horizontalRadius p
  dsimp
  rw [geographic, hr, Real.sin_arcsin hz.1 hz.2,
    mul_comm (Real.cos z.arg), mul_comm (Real.sin z.arg),
    Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  exact vec3_coordinates p

/-- The same coordinates on a positive-radius sphere. -/
theorem exists_geographic_radius (r : ℝ) (hr : 0 < r) (p : Sphere r) :
    ∃ q ∈ geographicDomain, r • geographic q.1 q.2 = (p : E3) := by
  obtain ⟨q, hq, he⟩ := exists_geographic (sphereUnscale r hr p)
  refine ⟨q, hq, ?_⟩
  rw [he, coe_sphereUnscale, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

/-- Single-valued geographic coordinates away from the poles, with one seam representative. -/
def geographicRegularDomain : Set (ℝ × ℝ) :=
  Ioc (-Real.pi) Real.pi ×ˢ Ioo (-(Real.pi / 2)) (Real.pi / 2)

/-- The geographic inverse uses the principal longitude and the latitude. -/
def geographicInverse (p : E3) : ℝ × ℝ :=
  (Complex.arg (⟨p 0, p 1⟩ : ℂ), Real.arcsin (p 2))

theorem geographicInverse_geographic (q : ℝ × ℝ) (hq : q ∈ geographicRegularDomain) :
    geographicInverse (geographic q.1 q.2) = q := by
  apply Prod.ext
  · have he : (⟨Real.cos q.1 * Real.cos q.2, Real.sin q.1 * Real.cos q.2⟩ : ℂ) =
        (Real.cos q.2 : ℂ) * (Complex.cos (q.1 : ℂ) + Complex.sin (q.1 : ℂ) * Complex.I) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, mul_comm]
    change Complex.arg _ = q.1
    rw [show (⟨geographic q.1 q.2 0, geographic q.1 q.2 1⟩ : ℂ) = _ from he]
    exact Complex.arg_mul_cos_add_sin_mul_I (Real.cos_pos_of_mem_Ioo hq.2) hq.1
  · exact Real.arcsin_sin hq.2.1.le hq.2.2.le

theorem geographic_injOn :
    InjOn (fun q : ℝ × ℝ => geographic q.1 q.2) geographicRegularDomain := by
  intro q hq s hs H
  have he := congrArg geographicInverse H
  simpa only [geographicInverse_geographic q hq, geographicInverse_geographic s hs] using he

end SphericalGeometry
