module

public import SphericalGeometry.Arc.Basic

/-! # Cross products and the inward normals of a spherical triangle -/

public section
open InnerProductGeometry
open scoped InnerProductSpace
namespace SphericalGeometry

/-- A nonzero cross product gives a nondegenerate minor endpoint angle. -/
theorem sdist_mem_Ioo_of_cross_ne_zero (p q : UnitSphere)
    (h : cross (p : E3) (q : E3) ≠ 0) : sdist p q ∈ Set.Ioo 0 Real.pi := by
  have hs : Real.sin (sdist p q) ≠ 0 := by
    rw [← norm_cross_unit]
    exact norm_ne_zero_iff.mpr h
  constructor
  · exact lt_of_le_of_ne (sdist_nonneg p q) (by intro he; rw [← he, Real.sin_zero] at hs; exact hs rfl)
  · exact lt_of_le_of_ne (sdist_le_pi p q) (by intro he; rw [he, Real.sin_pi] at hs; exact hs rfl)

theorem inner_cross_cycle (p q r : E3) :
    ⟪p, cross q r⟫_ℝ = ⟪q, cross r p⟫_ℝ := by
  simp only [cross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  exact triple_product_permutation _ _ _

theorem cross_inner_cross (p q r s : E3) :
    ⟪cross p q, cross r s⟫_ℝ = ⟪p, r⟫_ℝ * ⟪q, s⟫_ℝ - ⟪p, s⟫_ℝ * ⟪q, r⟫_ℝ := by
  simp only [cross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [cross_dot_cross]
  ring

/-- Antisymmetry of the ambient cross product. -/
theorem cross_swap (u v : E3) : cross u v = -cross v u := by
  ext i
  fin_cases i <;> simp [cross, cross_apply] <;> ring

theorem cross_smul_left (s : ℝ) (u v : E3) : cross (s • u) v = s • cross u v := by
  ext i
  fin_cases i <;> simp [cross, cross_apply]

theorem cross_smul_right (s : ℝ) (u v : E3) : cross u (s • v) = s • cross u v := by
  ext i
  fin_cases i <;> simp [cross, cross_apply]

theorem cross_neg_left (u v : E3) : cross (-u) v = -cross u v := by
  simpa only [neg_one_smul] using cross_smul_left (-1) u v

theorem cross_neg_right (u v : E3) : cross u (-v) = -cross u v := by
  simpa only [neg_one_smul] using cross_smul_right (-1) u v

/-- The vector triple product identity. -/
theorem cross_cross_eq (x u v : E3) :
    cross x (cross u v) = ⟪x, v⟫_ℝ • u - ⟪x, u⟫_ℝ • v := by
  ext i
  fin_cases i <;>
    simp [cross, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ,
      cross_apply] <;> ring

/-- Cramer's reconstruction formula in vector form. -/
theorem triple_product_smul (p q r x : E3) :
    ⟪p, cross q r⟫_ℝ • x =
      ⟪x, cross q r⟫_ℝ • p + ⟪x, cross r p⟫_ℝ • q + ⟪x, cross p q⟫_ℝ • r := by
  ext i
  fin_cases i <;>
    simp [cross, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ,
      cross_apply] <;> ring

theorem norm_tangentDirection (p q : UnitSphere) :
    ‖tangentDirection p q‖ = ‖cross (p : E3) (q : E3)‖ := by
  rw [tangentDirection, ← cos_sdist, norm_transverse, norm_cross_unit]

/-- The inward normals of the two incident edges form the supplement of the tangent angle. -/
theorem angle_cross_eq_pi_sub_sphericalAngle (p q r : UnitSphere) :
    angle (cross (r : E3) (p : E3)) (cross (p : E3) (q : E3)) =
      Real.pi - sphericalAngle q p r := by
  have hi : ⟪cross (r : E3) (p : E3), cross (p : E3) (q : E3)⟫_ℝ =
      -⟪tangentDirection p q, tangentDirection p r⟫_ℝ := by
    rw [cross_inner_cross]
    simp only [tangentDirection, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, sphere_norm]
    rw [real_inner_comm (p : E3) (r : E3), real_inner_comm (q : E3) (p : E3),
      real_inner_comm (q : E3) (r : E3)]
    ring
  have hn : ‖cross (r : E3) (p : E3)‖ = ‖tangentDirection p r‖ := by
    rw [norm_tangentDirection, norm_cross_unit, norm_cross_unit, sdist_comm]
  rw [angle, hi, hn, ← norm_tangentDirection, neg_div, Real.arccos_neg,
    sphericalAngle, angle, mul_comm ‖tangentDirection p r‖]

end SphericalGeometry
