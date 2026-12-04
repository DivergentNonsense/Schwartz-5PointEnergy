module

public import SphericalGeometry.Foundation.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # Orthogonal transport of two vectors with the same Gram matrix -/

public section
open scoped InnerProductSpace
namespace SphericalGeometry

/-- Two ordered pairs with the same norms and inner product are orthogonally congruent. -/
theorem exists_orthogonal_map_pair (x y u v : E3)
    (hx : ‖x‖ = ‖u‖) (hy : ‖y‖ = ‖v‖)
    (hxy : ⟪x, y⟫_ℝ = ⟪u, v⟫_ℝ) :
    ∃ Q : E3 ≃ₗᵢ[ℝ] E3, Q x = u ∧ Q y = v := by
  let Q := (ℝ ∙ (x - u))ᗮ.reflection
  have hQ : Q x = u := Submodule.reflection_sub hx
  let R := (ℝ ∙ (Q y - v))ᗮ.reflection
  have hR : R (Q y) = v := Submodule.reflection_sub ((Q.norm_map y).trans hy)
  have hfix : R u = u := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    rw [inner_sub_left, sub_eq_zero]
    calc
      ⟪Q y, u⟫_ℝ = ⟪u, Q y⟫_ℝ := real_inner_comm _ _
      _ = ⟪x, y⟫_ℝ := by rw [← hQ, Q.inner_map_map]
      _ = ⟪u, v⟫_ℝ := hxy
      _ = ⟪v, u⟫_ℝ := real_inner_comm _ _
  exact ⟨Q.trans R, by simpa using hQ ▸ hfix, hR⟩

end SphericalGeometry
