module

public import FivePointEnergy.Geometry.Stereographic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Axis-parallel slices in Schwartz's energy estimate

The inverse stereographic image of a planar coordinate line lies in a plane
through the north pole. Its intersection with the unit sphere has an explicit
center and squared radius. These identities are geometric inputs to the
estimates for line segments and squares in Schwartz's §9.6.
-/

@[expose] public section

namespace FivePointEnergy

open scoped InnerProductSpace

/-- Normal to the plane containing the inverse image of a line with one fixed
coordinate. For coordinate 0, the equation is X₀ + c X₂ = c. -/
noncomputable def axisSliceNormal (i : Fin 2) (c : ℝ) : E3 :=
  if i = 0 then !₂[1, 0, c] else !₂[0, 1, c]

/-- Center of the circle obtained by intersecting the slice plane with the unit sphere. -/
noncomputable def axisSliceCenter (i : Fin 2) (c : ℝ) : E3 :=
  (c / (1 + c ^ 2)) • axisSliceNormal i c

private theorem axisSliceNormal_norm_sq (i : Fin 2) (c : ℝ) :
    ‖axisSliceNormal i c‖ ^ 2 = 1 + c ^ 2 := by
  fin_cases i <;> simp [axisSliceNormal, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

private theorem inner_axisSliceNormal (v : E3) (i : Fin 2) (c : ℝ) :
    ⟪v, axisSliceNormal i c⟫_ℝ = v i.castSucc + c * v 2 := by
  fin_cases i
  all_goals
    simp only [axisSliceNormal, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three]
    simp
    ring

/-- The inverse stereographic image of an axis-parallel slice satisfies its
spherical plane equation. -/
theorem inverseStereo_mem_axisSlicePlane (i : Fin 2) (c : ℝ) (p : Plane)
    (hp : p i = c) :
    ⟪(inverseStereo p : E3), axisSliceNormal i c⟫_ℝ = c := by
  rw [inner_axisSliceNormal]
  fin_cases i
  · change p 0 = c at hp
    change (inverseStereo p : E3) 0 + c * (inverseStereo p : E3) 2 = c
    rw [inverseStereo_coord_zero, inverseStereo_coord_two, hp]
    ring
  · change p 1 = c at hp
    change (inverseStereo p : E3) 1 + c * (inverseStereo p : E3) 2 = c
    rw [inverseStereo_coord_one, inverseStereo_coord_two, hp]
    ring

/-- Every sphere point on the slice plane is at the same distance from the slice center. -/
theorem norm_sub_axisSliceCenter_sq (i : Fin 2) (c : ℝ) (x : UnitSphere)
    (hx : ⟪(x : E3), axisSliceNormal i c⟫_ℝ = c) :
    ‖(x : E3) - axisSliceCenter i c‖ ^ 2 = 1 / (1 + c ^ 2) := by
  have hnorm : ‖(x : E3)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using x.property
  have hden : (1 + c ^ 2 : ℝ) ≠ 0 := by positivity
  rw [axisSliceCenter, norm_sub_sq_real, hnorm, real_inner_smul_right, hx,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, axisSliceNormal_norm_sq]
  field_simp [hden]
  ring

/-- Squared radius of the circle containing the inverse image of a planar coordinate line. -/
theorem inverseStereo_axisSlice_radiusSq (i : Fin 2) (c : ℝ) (p : Plane)
    (hp : p i = c) :
    ‖(inverseStereo p : E3) - axisSliceCenter i c‖ ^ 2 = 1 / (1 + c ^ 2) :=
  norm_sub_axisSliceCenter_sq i c (inverseStereo p) (inverseStereo_mem_axisSlicePlane i c p hp)

end FivePointEnergy