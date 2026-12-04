module

public import SphericalGeometry.Sphere.Basic

/-! # Selected short great-circle arcs

A short arc stores an orthonormal frame with prescribed endpoints. Its parameter
interval is `[0, sdist p q]`. At antipodal endpoints the second frame vector records
the chosen semicircle. At coincident endpoints the geometric image is a singleton.
-/

@[expose] public section
noncomputable section
open Set InnerProductGeometry
open scoped InnerProductSpace

namespace SphericalGeometry

/-- Every unit vector admits a perpendicular unit vector in three dimensions. -/
theorem exists_frame_at (p : UnitSphere) : ∃ F : OrthonormalFrame, F.u = (p : E3) := by
  have hex : ∃ w : E3, w ≠ 0 ∧ ⟪(p : E3), w⟫_ℝ = 0 := by
    by_cases h : (p : E3) 0 = 0 ∧ (p : E3) 1 = 0
    · refine ⟨vec3 1 0 0, ?_, ?_⟩
      · intro H
        have := congrArg (fun x : E3 => x 0) H
        simp [vec3] at this
      · simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ,
          vec3, h.1]
    · refine ⟨vec3 (-(p : E3) 1) ((p : E3) 0) 0, ?_, ?_⟩
      · intro H
        have H0 := congrArg (fun x : E3 => x 0) H
        have H1 := congrArg (fun x : E3 => x 1) H
        apply h
        constructor
        · simpa [vec3] using H1
        · simpa [vec3] using H0
      · simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ, vec3]
        ring
  obtain ⟨w, hw, hpw⟩ := hex
  refine ⟨⟨p, normalizedUnit w hw, sphere_norm p, sphere_norm _, ?_⟩, rfl⟩
  simp [coe_normalizedUnit, real_inner_smul_right, hpw]

/-- A frame with specified first vector, used also for degenerate arcs. -/
def frameAt (p : UnitSphere) : OrthonormalFrame := (exists_frame_at p).choose

@[simp] theorem frameAt_u (p : UnitSphere) : (frameAt p).u = (p : E3) :=
  (exists_frame_at p).choose_spec

theorem sdist_eq_pi_iff_right (p q : UnitSphere) : sdist p q = Real.pi ↔ q = antipode p := by
  rw [sdist_eq_pi_iff]
  constructor
  · intro H
    simpa using (congrArg antipode H).symm
  · intro H
    rw [H, antipode_antipode]

/-- The nonzero transverse component of two distinct, nonantipodal unit vectors. -/
theorem norm_transverse (p q : UnitSphere) :
    ‖(q : E3) - Real.cos (sdist p q) • (p : E3)‖ = Real.sin (sdist p q) := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (sdist_nonneg p q) (sdist_le_pi p q)
  apply (sq_eq_sq₀ (norm_nonneg _) hs).mp
  rw [norm_sub_sq_real, sphere_norm, norm_smul, sphere_norm, mul_one,
    Real.norm_eq_abs, sq_abs, real_inner_smul_right, real_inner_comm, ← cos_sdist]
  nlinarith [Real.sin_sq_add_cos_sq (sdist p q)]

/-- The frame determined by two distinct, nonantipodal endpoints. -/
def endpointFrame (p q : UnitSphere) (h0 : 0 < sdist p q) (hπ : sdist p q < Real.pi) :
    OrthonormalFrame where
  u := p
  v := (Real.sin (sdist p q))⁻¹ • ((q : E3) - Real.cos (sdist p q) • (p : E3))
  norm_u := sphere_norm p
  norm_v := by
    rw [norm_smul, norm_transverse, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (Real.sin_pos_of_pos_of_lt_pi h0 hπ))]
    exact inv_mul_cancel₀ (Real.sin_pos_of_pos_of_lt_pi h0 hπ).ne'
  inner_uv := by
    simp [inner_sub_right, real_inner_smul_right,
      cos_sdist]

theorem endpointFrame_finish (p q : UnitSphere) (h0 : 0 < sdist p q)
    (hπ : sdist p q < Real.pi) :
    (endpointFrame p q h0 hπ).arc (sdist p q) = (q : E3) := by
  have hs := (Real.sin_pos_of_pos_of_lt_pi h0 hπ).ne'
  simp [OrthonormalFrame.arc, endpointFrame, smul_smul, hs]

/-- A selected minor great-circle arc or semicircle, with its actual endpoint data. -/
structure ShortArc (p q : UnitSphere) where
  frame : OrthonormalFrame
  start : frame.u = (p : E3)
  finish : frame.arc (sdist p q) = (q : E3)

namespace ShortArc

/-- The coincident-endpoint arc. -/
def constant (p : UnitSphere) : ShortArc p p where
  frame := frameAt p
  start := frameAt_u p
  finish := by simp

/-- A semicircle determined by its initial unit tangent vector. -/
def semicircle (p : UnitSphere) (v : E3) (hv : ‖v‖ = 1)
    (hpv : ⟪(p : E3), v⟫_ℝ = 0) : ShortArc p (antipode p) where
  frame := ⟨p, v, sphere_norm p, hv, hpv⟩
  start := rfl
  finish := by simp

/-- The frame construction supplies a selected arc between any two sphere points. -/
def between (p q : UnitSphere) : ShortArc p q := by
  classical
  by_cases h0 : p = q
  · subst q; exact constant p
  by_cases hπ : q = antipode p
  · subst q
    exact { frame := frameAt p, start := frameAt_u p, finish := by simp }
  have hpos : 0 < sdist p q :=
    lt_of_le_of_ne (sdist_nonneg p q) (Ne.symm (mt (sdist_eq_zero_iff p q).mp h0))
  have hlt : sdist p q < Real.pi :=
    lt_of_le_of_ne (sdist_le_pi p q) (mt (sdist_eq_pi_iff_right p q).mp hπ)
  exact ⟨endpointFrame p q hpos hlt, rfl, endpointFrame_finish p q hpos hlt⟩

/-- Angular parametrization of the selected arc. -/
def point {p q : UnitSphere} (A : ShortArc p q) (t : ℝ) : UnitSphere := A.frame.sphereArc t

@[simp] theorem point_zero {p q : UnitSphere} (A : ShortArc p q) : A.point 0 = p := by
  apply Subtype.ext
  exact A.frame.arc_zero.trans A.start

@[simp] theorem point_finish {p q : UnitSphere} (A : ShortArc p q) :
    A.point (sdist p q) = q := Subtype.ext A.finish

/-- The actual compact region traced by the angular parametrization. -/
def region {p q : UnitSphere} (A : ShortArc p q) : Region UnitSphere :=
  Region.ofIntervalImage 0 (sdist p q) A.point A.frame.continuous_sphereArc.continuousOn

theorem mem_region {p q : UnitSphere} (A : ShortArc p q) (x : UnitSphere) :
    x ∈ A.region ↔ ∃ t ∈ Icc 0 (sdist p q), A.point t = x := Iff.rfl

theorem endpoints_mem_region {p q : UnitSphere} (A : ShortArc p q) :
    p ∈ A.region ∧ q ∈ A.region := by
  constructor
  · exact ⟨0, ⟨le_rfl, sdist_nonneg p q⟩, A.point_zero⟩
  · exact ⟨sdist p q, ⟨sdist_nonneg p q, le_rfl⟩, A.point_finish⟩

theorem region_self (p : UnitSphere) (A : ShortArc p p) : A.region = Region.singleton p := by
  apply Region.ext
  intro x
  change (∃ t ∈ Icc 0 (sdist p p), A.point t = x) ↔ x = p
  simp only [sdist_self, Icc_self, mem_singleton_iff, exists_eq_left, point_zero, eq_comm]

/-- The endpoint tangent is uniquely determined when the endpoint angle is in `(0,π)`. -/
theorem frame_v_eq {p q : UnitSphere} (A B : ShortArc p q)
    (hpq : p ≠ q) (hanti : q ≠ antipode p) : A.frame.v = B.frame.v := by
  have hpos : 0 < sdist p q :=
    lt_of_le_of_ne (sdist_nonneg p q) (Ne.symm (mt (sdist_eq_zero_iff p q).mp hpq))
  have hlt : sdist p q < Real.pi :=
    lt_of_le_of_ne (sdist_le_pi p q) (mt (sdist_eq_pi_iff_right p q).mp hanti)
  have hs := (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'
  have he := A.finish.trans B.finish.symm
  simp only [OrthonormalFrame.arc, A.start, B.start] at he
  have hv := congrArg (fun x : E3 => (Real.sin (sdist p q))⁻¹ • x) (add_left_cancel he)
  simpa [smul_smul, hs] using hv

/-- All selections agree on the parameter interval for nonantipodal endpoints. -/
theorem point_eq_of_not_antipodal {p q : UnitSphere} (A B : ShortArc p q)
    (hanti : q ≠ antipode p) {t : ℝ} (ht : t ∈ Icc 0 (sdist p q)) :
    A.point t = B.point t := by
  by_cases hpq : p = q
  · subst q
    have ht0 : t = 0 := by simpa using ht
    simp [ht0]
  · apply Subtype.ext
    change A.frame.arc t = B.frame.arc t
    simp only [OrthonormalFrame.arc, A.start, B.start, A.frame_v_eq B hpq hanti]

/-- The short arc as a geometric region is unique for nonantipodal endpoints. -/
theorem region_eq_of_not_antipodal {p q : UnitSphere} (A B : ShortArc p q)
    (hanti : q ≠ antipode p) : A.region = B.region := by
  apply Region.ext
  intro x
  constructor <;> rintro ⟨t, ht, rfl⟩
  · exact ⟨t, ht, (A.point_eq_of_not_antipodal B hanti ht).symm⟩
  · exact ⟨t, ht, A.point_eq_of_not_antipodal B hanti ht⟩

/-- The unit normal of the selected great-circle plane. -/
def normal {p q : UnitSphere} (A : ShortArc p q) : UnitSphere :=
  ⟨cross A.frame.u A.frame.v, by
    rw [Metric.mem_sphere, dist_zero_right, norm_cross, A.frame.norm_u, A.frame.norm_v,
      (inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp A.frame.inner_uv, Real.sin_pi_div_two]
    norm_num⟩

theorem region_subset_greatCircle {p q : UnitSphere} (A : ShortArc p q) :
    (A.region : Set UnitSphere) ⊆ greatCircle 1 A.normal := by
  rintro x ⟨t, _, rfl⟩
  change ⟪cross A.frame.u A.frame.v, A.frame.arc t⟫_ℝ = 0
  rw [real_inner_comm, OrthonormalFrame.arc, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, inner_self_cross, inner_cross_self]
  ring

/-- The angular parameter is injective on the selected closed short interval. -/
theorem point_injOn {p q : UnitSphere} (A : ShortArc p q) :
    InjOn A.point (Icc 0 (sdist p q)) := by
  intro s hs t ht H
  have he := congrArg (fun x : UnitSphere => angle (A.frame.arc 0) (x : E3)) H
  change angle (A.frame.arc 0) (A.frame.arc s) = angle (A.frame.arc 0) (A.frame.arc t) at he
  rwa [A.frame.angle_arc_zero hs.1 (hs.2.trans (sdist_le_pi p q)),
    A.frame.angle_arc_zero ht.1 (ht.2.trans (sdist_le_pi p q))] at he

/-- The initial tangent determines the midpoint of a selected semicircle. -/
theorem semicircle_midpoint (p : UnitSphere) (v : E3) (hv : ‖v‖ = 1)
    (hpv : ⟪(p : E3), v⟫_ℝ = 0) :
    ((semicircle p v hv hpv).point (Real.pi / 2) : E3) = v := by
  simp [point, semicircle, OrthonormalFrame.sphereArc, OrthonormalFrame.arc]

/-- Distinct nonantipodal endpoints determine the selected oriented normal. -/
theorem normal_eq {p q : UnitSphere} (A B : ShortArc p q)
    (hpq : p ≠ q) (hanti : q ≠ antipode p) : A.normal = B.normal := by
  apply Subtype.ext
  change cross A.frame.u A.frame.v = cross B.frame.u B.frame.v
  rw [A.start, B.start, A.frame_v_eq B hpq hanti]

end ShortArc
end SphericalGeometry
