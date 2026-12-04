module

public import FivePointEnergy.Geometry.Basic
public import SphericalGeometry.Projection.Stereographic
public import SphericalGeometry.Projection.Backend.Lengths
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! Schwartz's coordinates obtained by scaling the verified affine tangent chart. -/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace FivePointEnergy

theorem plane_norm_sq (p : Plane) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]

theorem plane_sub_norm_sq (p q : Plane) :
    ‖p - q‖ ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [plane_norm_sq]
  rfl

private theorem vec3_pole_norm (z : ℝ) (hz : z ^ 2 = 1) :
    ‖SphericalGeometry.vec3 0 0 z‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [SphericalGeometry.norm_sq_vec3, hz]
  norm_num

/-- The pole of Schwartz's stereographic projection. -/
def northPole : UnitSphere :=
  ⟨SphericalGeometry.vec3 0 0 1, by
    simpa only [Metric.mem_sphere, dist_zero_right] using
      vec3_pole_norm 1 (by norm_num)⟩

def southPole : UnitSphere :=
  ⟨SphericalGeometry.vec3 0 0 (-1), by
    simpa only [Metric.mem_sphere, dist_zero_right] using
      vec3_pole_norm (-1) (by norm_num)⟩

@[simp] theorem northPole_val : (northPole : E3) = SphericalGeometry.vec3 0 0 1 := rfl

private theorem southPole_val : (southPole : E3) = SphericalGeometry.vec3 0 0 (-1) := rfl

private theorem antipode_southPole : SphericalGeometry.antipode southPole = northPole := by
  apply Subtype.ext
  change -(southPole : E3) = (northPole : E3)
  ext i
  fin_cases i <;> simp [southPole_val]

private theorem inner_southPole (v : E3) : ⟪(southPole : E3), v⟫_ℝ = -v 2 := by
  simp [southPole_val, PiLp.inner_apply, Fin.sum_univ_succ, RCLike.inner_apply]

private theorem inner_northPole (v : E3) : ⟪(northPole : E3), v⟫_ℝ = v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, RCLike.inner_apply]

/-- The point on the affine tangent plane corresponding to Schwartz's planar point.
The verified tangent-plane chart uses twice Schwartz's planar coordinates. -/
def tangentPoint (p : Plane) : SphericalGeometry.TangentPlane southPole :=
  ⟨SphericalGeometry.vec3 (2 * p 0) (2 * p 1) (-1), by
    change ⟪(southPole : E3), SphericalGeometry.vec3 (2 * p 0) (2 * p 1) (-1)⟫_ℝ = 1
    simp [inner_southPole]⟩

private theorem tangentPoint_val (p : Plane) : (tangentPoint p : E3) =
    SphericalGeometry.vec3 (2 * p 0) (2 * p 1) (-1) := rfl

private theorem norm_tangentPoint_sub (p : Plane) :
    ‖(tangentPoint p : E3) - (southPole : E3)‖ ^ 2 = 4 * ‖p‖ ^ 2 := by
  rw [SphericalGeometry.norm_sq_coordinates, plane_norm_sq]
  simp [PiLp.sub_apply, tangentPoint_val, southPole_val]
  ring

private theorem dist_tangentPoint_sq (p q : Plane) :
    dist (tangentPoint p : E3) (tangentPoint q : E3) ^ 2 = 4 * dist p q ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, SphericalGeometry.norm_sq_coordinates, plane_sub_norm_sq]
  simp [PiLp.sub_apply, tangentPoint_val]
  ring

/-- Inverse stereographic projection in Schwartz's planar coordinates. -/
def inverseStereo (p : Plane) : UnitSphere :=
  (SphericalGeometry.tangentStereographicInverse southPole (tangentPoint p)).val

theorem inverseStereo_ne_northPole (p : Plane) : inverseStereo p ≠ northPole := by
  rw [← antipode_southPole]
  exact (SphericalGeometry.tangentStereographicInverse southPole (tangentPoint p)).property

private theorem stereoVector_inverseStereo (p : Plane) :
    SphericalGeometry.stereographicVector southPole (inverseStereo p) = (tangentPoint p : E3) := by
  exact congrArg (fun q : SphericalGeometry.TangentPlane southPole => (q : E3))
    (SphericalGeometry.tangentStereographic_inverse_right southPole (tangentPoint p))

theorem inverseStereo_injective : Function.Injective inverseStereo := by
  intro p q h
  have ht : (tangentPoint p : E3) = (tangentPoint q : E3) := by
    rw [← stereoVector_inverseStereo, ← stereoVector_inverseStereo, h]
  ext i
  fin_cases i
  · change p 0 = q 0
    have hx := congrArg (fun x : E3 => x 0) ht
    simp only [tangentPoint_val, SphericalGeometry.vec3_zero] at hx
    linarith
  · change p 1 = q 1
    have hy := congrArg (fun x : E3 => x 1) ht
    simp only [tangentPoint_val, SphericalGeometry.vec3_one] at hy
    linarith

/-- Every sphere point other than the pole has an avatar in the planar chart. -/
theorem exists_inverseStereo {q : UnitSphere} (hq : q ≠ northPole) :
    ∃ p : Plane, inverseStereo p = q := by
  let q' : SphericalGeometry.StereographicDomain southPole :=
    ⟨q, by simpa only [antipode_southPole] using hq⟩
  let y := SphericalGeometry.tangentStereographic southPole q'
  have hy : (y : E3) 2 = -1 := by
    have h := y.property
    rw [inner_southPole] at h
    linarith
  let p := plane ((y : E3) 0 / 2) ((y : E3) 1 / 2)
  have hp : tangentPoint p = y := by
    apply Subtype.ext
    rw [tangentPoint_val]
    ext i
    fin_cases i
    · change 2 * ((y : E3) 0 / 2) = (y : E3) 0
      ring
    · change 2 * ((y : E3) 1 / 2) = (y : E3) 1
      ring
    · change -1 = (y : E3) 2
      exact hy.symm
  refine ⟨p, ?_⟩
  unfold inverseStereo
  rw [hp]
  exact congrArg Subtype.val (SphericalGeometry.tangentStereographic_inverse_left southPole q')
theorem inverseStereo_val (p : Plane) :
    (inverseStereo p : E3) =
      SphericalGeometry.vec3 (2 * p 0 / (1 + ‖p‖ ^ 2)) (2 * p 1 / (1 + ‖p‖ ^ 2))
        (1 - 2 / (1 + ‖p‖ ^ 2)) := by
  unfold inverseStereo
  rw [SphericalGeometry.tangentStereographicInverse_formula, norm_tangentPoint_sub]
  have hd : (0 : ℝ) < 1 + ‖p‖ ^ 2 := by positivity
  have he : (0 : ℝ) < 4 * ‖p‖ ^ 2 + 4 := by positivity
  ext i
  fin_cases i <;>
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, southPole_val,
      tangentPoint_val]
  · change (4 * ‖p‖ ^ 2 + 4)⁻¹ * ((4 - 4 * ‖p‖ ^ 2) * 0 + 4 * (2 * p 0 - 0)) =
      2 * p 0 / (1 + ‖p‖ ^ 2)
    field_simp [hd.ne', he.ne']
    ring
  · change (4 * ‖p‖ ^ 2 + 4)⁻¹ * ((4 - 4 * ‖p‖ ^ 2) * 0 + 4 * (2 * p 1 - 0)) =
      2 * p 1 / (1 + ‖p‖ ^ 2)
    field_simp [hd.ne', he.ne']
    ring
  · change (4 * ‖p‖ ^ 2 + 4)⁻¹ * ((4 - 4 * ‖p‖ ^ 2) * (-1) + 4 * ((-1) - (-1))) =
      1 - 2 / (1 + ‖p‖ ^ 2)
    field_simp [hd.ne', he.ne']
    ring

theorem inverseStereo_coord_zero (p : Plane) :
    (inverseStereo p : E3) 0 = 2 * p 0 / (1 + ‖p‖ ^ 2) := by
  rw [inverseStereo_val, SphericalGeometry.vec3_zero]

theorem inverseStereo_coord_one (p : Plane) :
    (inverseStereo p : E3) 1 = 2 * p 1 / (1 + ‖p‖ ^ 2) := by
  rw [inverseStereo_val, SphericalGeometry.vec3_one]

theorem inverseStereo_coord_two (p : Plane) :
    (inverseStereo p : E3) 2 = 1 - 2 / (1 + ‖p‖ ^ 2) := by
  rw [inverseStereo_val, SphericalGeometry.vec3_two]

private theorem stereoDen_inverseStereo (p : Plane) :
    1 + ⟪(southPole : E3), (inverseStereo p : E3)⟫_ℝ = 2 / (1 + ‖p‖ ^ 2) := by
  rw [inner_southPole, inverseStereo_coord_two]
  ring

theorem chordSq_inverseStereo (p q : Plane) :
    chordSq (inverseStereo p) (inverseStereo q) =
      4 * dist p q ^ 2 / ((1 + ‖p‖ ^ 2) * (1 + ‖q‖ ^ 2)) := by
  have h := SphericalGeometry.stereographic_dist_sq southPole (inverseStereo p) (inverseStereo q)
    (by simpa only [antipode_southPole] using inverseStereo_ne_northPole p)
    (by simpa only [antipode_southPole] using inverseStereo_ne_northPole q)
  rw [stereoVector_inverseStereo, stereoVector_inverseStereo, dist_tangentPoint_sq,
    stereoDen_inverseStereo, stereoDen_inverseStereo] at h
  have hp : (0 : ℝ) < 1 + ‖p‖ ^ 2 := by positivity
  have hq : (0 : ℝ) < 1 + ‖q‖ ^ 2 := by positivity
  apply (eq_div_iff (mul_ne_zero hp.ne' hq.ne')).mpr
  rw [chordSq, dist_eq_norm]
  field_simp [hp.ne', hq.ne'] at h
  nlinarith only [h]

theorem chordSq_inverseStereo_northPole (p : Plane) :
    chordSq (inverseStereo p) northPole = 4 / (1 + ‖p‖ ^ 2) := by
  rw [chordSq, dist_eq_norm, norm_sub_sq_real, SphericalGeometry.sphere_norm,
    SphericalGeometry.sphere_norm, real_inner_comm, inner_northPole, inverseStereo_coord_two]
  ring

/-- Label the four chart points first and the north pole last. -/
def avatar (p : Fin 4 → Plane) : Config 5 :=
  Fin.lastCases northPole (fun i => inverseStereo (p i))

@[simp] theorem avatar_castSucc (p : Fin 4 → Plane) (i : Fin 4) :
    avatar p i.castSucc = inverseStereo (p i) := by simp [avatar]

@[simp] theorem avatar_last (p : Fin 4 → Plane) : avatar p (Fin.last 4) = northPole := by
  simp only [avatar, Fin.lastCases_last]

/-- An avatar is valid exactly when its four planar points are distinct. -/
theorem valid_avatar_iff (p : Fin 4 → Plane) : Valid (avatar p) ↔ Function.Injective p := by
  constructor
  · intro h i j hij
    apply Fin.castSucc_injective
    apply h
    simpa only [avatar_castSucc] using congrArg inverseStereo hij
  · intro h i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · intro _
      rfl
    · intro hij
      exact False.elim (inverseStereo_ne_northPole _ (by simpa only [avatar_last,
        avatar_castSucc] using hij.symm))
    · intro hij
      exact False.elim (inverseStereo_ne_northPole _ (by simpa only [avatar_last,
        avatar_castSucc] using hij))
    · intro hij
      exact congrArg Fin.castSucc (h (inverseStereo_injective
        (by simpa only [avatar_castSucc] using hij)))
/-- The even avatar of the triangular bipyramid used in the proof. -/
def tbpAvatar : Fin 4 → Plane :=
  ![plane 1 0, plane 0 (-(Real.sqrt 3 / 3)), plane (-1) 0, plane 0 (Real.sqrt 3 / 3)]

def tbp : Config 5 := avatar tbpAvatar

end FivePointEnergy
