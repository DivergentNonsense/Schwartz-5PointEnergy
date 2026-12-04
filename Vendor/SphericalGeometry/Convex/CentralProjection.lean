module

public import SphericalGeometry.Convex.Cone

/-! # Central projection from an open hemisphere to its tangent affine plane -/

@[expose] public section
noncomputable section
open Set
open scoped InnerProductSpace
namespace SphericalGeometry

/-- The open hemisphere with pole `n`. -/
abbrev OpenHemisphere (n : UnitSphere) := {p : UnitSphere // 0 < ⟪(n : E3), (p : E3)⟫_ℝ}

/-- The affine plane at unit height above the origin. -/
abbrev TangentPlane (n : UnitSphere) := {x : E3 // ⟪(n : E3), x⟫_ℝ = 1}

/-- The central projection, extended by the real inverse at height zero. -/
def centralProjection (n p : UnitSphere) : E3 :=
  (⟪(n : E3), (p : E3)⟫_ℝ)⁻¹ • (p : E3)

theorem inner_centralProjection (n p : UnitSphere) (hp : ⟪(n : E3), (p : E3)⟫_ℝ ≠ 0) :
    ⟪(n : E3), centralProjection n p⟫_ℝ = 1 := by
  rw [centralProjection, real_inner_smul_right, inv_mul_cancel₀ hp]

theorem tangentPlane_ne_zero (n : UnitSphere) (x : TangentPlane n) : (x : E3) ≠ 0 := by
  intro h
  have he := x.property
  rw [h, inner_zero_right] at he
  exact zero_ne_one he

/-- Radial normalization is the inverse of central projection on the affine plane. -/
def TangentPlane.toHemisphere {n : UnitSphere} (x : TangentPlane n) : OpenHemisphere n :=
  ⟨normalizedUnit (x : E3) (tangentPlane_ne_zero n x), by
    simp only [coe_normalizedUnit, real_inner_smul_right, x.property, mul_one]
    exact inv_pos.mpr (norm_pos_iff.mpr (tangentPlane_ne_zero n x))⟩

/-- Central projection takes an open-hemisphere point into the affine plane. -/
abbrev OpenHemisphere.toPlane {n : UnitSphere} (p : OpenHemisphere n) : TangentPlane n :=
  ⟨centralProjection n p.val, inner_centralProjection n p.val p.property.ne'⟩

@[simp] theorem OpenHemisphere.toPlane_toHemisphere {n : UnitSphere} (p : OpenHemisphere n) :
    p.toPlane.toHemisphere = p := by
  apply Subtype.ext
  apply Subtype.ext
  change ‖centralProjection n p.val‖⁻¹ • centralProjection n p.val = (p.val : E3)
  have hp := p.property
  simp [centralProjection, norm_smul, Real.norm_eq_abs, abs_of_pos hp,
    smul_smul, hp.ne']

@[simp] theorem TangentPlane.toHemisphere_toPlane {n : UnitSphere} (x : TangentPlane n) :
    x.toHemisphere.toPlane = x := by
  apply Subtype.ext
  change centralProjection n (normalizedUnit (x : E3) (tangentPlane_ne_zero n x)) = (x : E3)
  simp [centralProjection, real_inner_smul_right, x.property, smul_smul,
    norm_ne_zero_iff.mpr (tangentPlane_ne_zero n x)]

/-- The central projection homeomorphism preserves the actual relative topologies. -/
def centralProjectionHomeomorph (n : UnitSphere) : OpenHemisphere n ≃ₜ TangentPlane n where
  toFun := OpenHemisphere.toPlane
  invFun := TangentPlane.toHemisphere
  left_inv := OpenHemisphere.toPlane_toHemisphere
  right_inv := TangentPlane.toHemisphere_toPlane
  continuous_toFun := by
    apply Continuous.subtype_mk
    change Continuous (fun p : OpenHemisphere n =>
      (⟪(n : E3), (p.val : E3)⟫_ℝ)⁻¹ • (p.val : E3))
    have hval : Continuous (fun p : OpenHemisphere n => (p.val : E3)) :=
      continuous_subtype_val.comp continuous_subtype_val
    have hh : Continuous (fun p : OpenHemisphere n => ⟪(n : E3), (p.val : E3)⟫_ℝ) :=
      continuous_const.inner hval
    exact (hh.inv₀ (fun p => p.property.ne')).smul hval
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    change Continuous (fun x : TangentPlane n => ‖(x : E3)‖⁻¹ • (x : E3))
    exact (continuous_subtype_val.norm.inv₀
      (fun x => norm_ne_zero_iff.mpr (tangentPlane_ne_zero n x))).smul continuous_subtype_val

/-- Normalizing a positive-height vector leaves its central projection unchanged. -/
theorem centralProjection_normalized (n : UnitSphere) (v : E3) (hv : v ≠ 0) :
    centralProjection n (normalizedUnit v hv) = (⟪(n : E3), v⟫_ℝ)⁻¹ • v := by
  simp only [centralProjection, coe_normalizedUnit, real_inner_smul_right, mul_inv_rev,
    inv_inv, smul_smul]
  rw [mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), mul_one]

/-- Positive-height unit vectors cannot be antipodal. -/
theorem ne_antipode_of_positive_height (n p q : UnitSphere)
    (hp : 0 < ⟪(n : E3), (p : E3)⟫_ℝ)
    (hq : 0 < ⟪(n : E3), (q : E3)⟫_ℝ) : q ≠ antipode p := by
  rintro rfl
  rw [coe_antipode, inner_neg_right] at hq
  linarith

/-- Central projection maps every minor great-circle arc to the actual affine segment. -/
theorem centralProjection_image_shortArc (n p q : UnitSphere)
    (hp : 0 < ⟪(n : E3), (p : E3)⟫_ℝ)
    (hq : 0 < ⟪(n : E3), (q : E3)⟫_ℝ) (A : ShortArc p q) :
    centralProjection n '' (A.region : Set UnitSphere) =
      segment ℝ (centralProjection n p) (centralProjection n q) := by
  by_cases he : p = q
  · subst q
    rw [A.region_self]
    change centralProjection n '' {p} = _
    simp
  have h₀ : 0 < sdist p q := lt_of_le_of_ne (sdist_nonneg p q)
    (Ne.symm (mt (sdist_eq_zero_iff p q).mp he))
  have hπ : sdist p q < Real.pi := lt_of_le_of_ne (sdist_le_pi p q)
    (mt (sdist_eq_pi_iff_right p q).mp (ne_antipode_of_positive_height n p q hp hq))
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨s,t,hs,ht,he⟩ := (A.mem_region_iff_nonnegative_combination h₀ hπ x).mp hx
    have hst : 0 < s + t := by
      by_contra hh
      have hs0 : s = 0 := by linarith
      have ht0 : t = 0 := by linarith
      exact unitSphere_ne_zero x (by simpa [hs0,ht0] using he)
    have hh : 0 < s * ⟪(n : E3), (p : E3)⟫_ℝ + t * ⟪(n : E3), (q : E3)⟫_ℝ := by
      by_cases hs0 : s = 0
      · have htpos : 0 < t := by linarith
        simpa [hs0] using mul_pos htpos hq
      · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hs (Ne.symm hs0)) hp)
          (mul_nonneg ht hq.le)
    have hhx : ⟪(n : E3), (x : E3)⟫_ℝ =
        s * ⟪(n : E3), (p : E3)⟫_ℝ + t * ⟪(n : E3), (q : E3)⟫_ℝ := by
      rw [he, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    let d := s * ⟪(n : E3), (p : E3)⟫_ℝ + t * ⟪(n : E3), (q : E3)⟫_ℝ
    refine ⟨s * ⟪(n : E3), (p : E3)⟫_ℝ / d,
      t * ⟪(n : E3), (q : E3)⟫_ℝ / d,
      div_nonneg (mul_nonneg hs hp.le) hh.le,
      div_nonneg (mul_nonneg ht hq.le) hh.le, ?_, ?_⟩
    · rw [← add_div, div_self hh.ne']
    · simp only [centralProjection, smul_smul, div_eq_mul_inv]
      rw [hhx, he, smul_add]
      simp only [smul_smul]
      congr 1 <;> congr 1 <;> dsimp [d] <;> field_simp [hp.ne', hq.ne']
  · rintro ⟨s,t,hs,ht,hst,rfl⟩
    let v := (s / ⟪(n : E3), (p : E3)⟫_ℝ) • (p : E3) +
      (t / ⟪(n : E3), (q : E3)⟫_ℝ) • (q : E3)
    have hvn : ⟪(n : E3), v⟫_ℝ = 1 := by
      simp only [v, inner_add_right, real_inner_smul_right,
        div_mul_cancel₀ _ hp.ne', div_mul_cancel₀ _ hq.ne', hst]
    have hv : v ≠ 0 := by intro he; rw [he, inner_zero_right] at hvn; exact zero_ne_one hvn
    refine ⟨normalizedUnit v hv, ?_, ?_⟩
    · apply (A.mem_region_iff_nonnegative_combination h₀ hπ _).mpr
      refine ⟨‖v‖⁻¹ * (s / ⟪(n : E3), (p : E3)⟫_ℝ),
        ‖v‖⁻¹ * (t / ⟪(n : E3), (q : E3)⟫_ℝ),
        mul_nonneg (inv_nonneg.mpr (norm_nonneg v)) (div_nonneg hs hp.le),
        mul_nonneg (inv_nonneg.mpr (norm_nonneg v)) (div_nonneg ht hq.le), ?_⟩
      simp only [coe_normalizedUnit, v, smul_add, smul_smul]
    · rw [centralProjection_normalized, hvn, inv_one, one_smul]
      simp only [v, centralProjection, div_eq_mul_inv, smul_smul]

end SphericalGeometry
