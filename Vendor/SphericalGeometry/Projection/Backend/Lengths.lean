module

public import SphericalGeometry.Projection.Backend.Stereographic

/-! # Metric identities for stereographic projection

The squared-distance identity proves the chord-ratio step in CSSG §5.2,
pp. 102–103. Positivity selects the geometric square root.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace SphericalGeometry

theorem cos_half_sdist_pos (A X : UnitSphere) (hX : X ≠ antipode A) :
    0 < Real.cos (sdist A X / 2) := by
  have hlt : sdist A X < Real.pi :=
    lt_of_le_of_ne (sdist_le_pi A X) (by
      intro h; exact hX ((sdist_eq_pi_iff X A).mp ((sdist_comm X A).trans h)))
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [sdist_nonneg A X, Real.pi_pos],
    by linarith⟩

/-- Squared chord-ratio identity on the actual punctured sphere. -/
theorem stereographic_dist_sq (A X Y : UnitSphere)
    (hX : X ≠ antipode A) (hY : Y ≠ antipode A) :
    dist (stereographicVector A X) (stereographicVector A Y) ^ 2 =
      4 * ‖(X : E3) - (Y : E3)‖ ^ 2 /
        ((1 + ⟪(A : E3), (X : E3)⟫_ℝ) * (1 + ⟪(A : E3), (Y : E3)⟫_ℝ)) := by
  have hx := (stereographic_den_pos A X hX).ne'
  have hy := (stereographic_den_pos A Y hY).ne'
  rw [dist_eq_norm, stereographicVector, stereographicVector, sub_sub_sub_cancel_right]
  simp only [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    norm_add_sq_real, sphere_norm, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_add_right, real_inner_self_eq_norm_sq,
    sphere_norm]
  rw [← real_inner_comm (X : E3) (A : E3)]
  field_simp [hx, hy]
  ring

/-- The positive square root of the chord-ratio identity. -/
theorem stereographic_dist (A X Y : UnitSphere)
    (hX : X ≠ antipode A) (hY : Y ≠ antipode A) :
    dist (stereographicVector A X) (stereographicVector A Y) =
      2 * Real.sin (sdist X Y / 2) /
        (Real.cos (sdist A X / 2) * Real.cos (sdist A Y / 2)) := by
  have hx := cos_half_sdist_pos A X hX
  have hy := cos_half_sdist_pos A Y hY
  have hs := stereographic_dist_sq A X Y hX hY
  have hcX := Real.cos_two_mul (sdist A X / 2)
  have hcY := Real.cos_two_mul (sdist A Y / 2)
  rw [show 2 * (sdist A X / 2) = sdist A X by ring, cos_sdist] at hcX
  rw [show 2 * (sdist A Y / 2) = sdist A Y by ring, cos_sdist] at hcY
  rw [norm_sub_eq_two_mul_sin_half_angle _ _ (sphere_norm _) (sphere_norm _)] at hs
  change _ = 4 * (2 * Real.sin (sdist X Y / 2)) ^ 2 / _ at hs
  rw [show 1 + ⟪(A : E3), (X : E3)⟫_ℝ = 2 * Real.cos (sdist A X / 2)^2 by linarith,
    show 1 + ⟪(A : E3), (Y : E3)⟫_ℝ = 2 * Real.cos (sdist A Y / 2)^2 by linarith] at hs
  apply (sq_eq_sq₀ dist_nonneg (div_nonneg (mul_nonneg (by norm_num)
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [sdist_nonneg X Y])
      (by linarith [sdist_le_pi X Y, Real.pi_pos]))) (mul_pos hx hy).le)).mp
  rw [hs]
  field_simp
  ring

end SphericalGeometry
