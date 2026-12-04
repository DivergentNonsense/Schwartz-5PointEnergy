module

public import SphericalGeometry.Foundation.InnerProduct
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Heights, great-circle coordinates, and longitude-height coordinates -/

@[expose] public section

noncomputable section

open Set
open scoped InnerProductSpace

namespace SphericalGeometry

/-- A vector with three real coordinates, using the Euclidean norm. -/
def vec3 (x y z : ℝ) : E3 := WithLp.toLp 2 ![x, y, z]

@[simp] theorem vec3_zero (x y z : ℝ) : vec3 x y z 0 = x := rfl
@[simp] theorem vec3_one (x y z : ℝ) : vec3 x y z 1 = y := rfl
@[simp] theorem vec3_two (x y z : ℝ) : vec3 x y z 2 = z := rfl

theorem norm_sq_coordinates (p : E3) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, add_assoc]

theorem norm_sq_vec3 (x y z : ℝ) :
    ‖vec3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  simp [norm_sq_coordinates]

/-- Height above the central plane orthogonal to a unit normal. -/
def height {r : ℝ} (n : UnitSphere) (p : Sphere r) : ℝ :=
  ⟪(n : E3), (p : E3)⟫_ℝ

theorem continuous_height {r : ℝ} (n : UnitSphere) :
    Continuous (height (r := r) n) :=
  continuous_const.inner continuous_subtype_val

def circleSection {r : ℝ} (n : UnitSphere) (h : ℝ) : Set (Sphere r) :=
  {p | height n p = h}

def heightSuperlevel {r : ℝ} (n : UnitSphere) (h : ℝ) : Set (Sphere r) :=
  {p | h ≤ height n p}

theorem isClosed_circleSection {r : ℝ} (n : UnitSphere) (h : ℝ) :
    IsClosed (circleSection (r := r) n h) :=
  isClosed_eq (continuous_height n) continuous_const

theorem isClosed_heightSuperlevel {r : ℝ} (n : UnitSphere) (h : ℝ) :
    IsClosed (heightSuperlevel (r := r) n h) :=
  isClosed_le continuous_const (continuous_height n)

/-- A finite family of closed linear height inequalities. -/
def finiteHeightIntersection {ι : Type*} [Fintype ι] {r : ℝ}
    (n : ι → UnitSphere) (h : ι → ℝ) : Set (Sphere r) :=
  ⋂ i, heightSuperlevel (n i) (h i)

theorem isClosed_finiteHeightIntersection {ι : Type*} [Fintype ι] {r : ℝ}
    (n : ι → UnitSphere) (h : ι → ℝ) :
    IsClosed (finiteHeightIntersection (r := r) n h) :=
  isClosed_iInter fun i => isClosed_heightSuperlevel (n i) (h i)

namespace OrthonormalFrame

/-- Unit-speed great-circle coordinates in a fixed orthogonal two-frame. -/
def arc (F : OrthonormalFrame) (t : ℝ) : E3 :=
  Real.cos t • F.u + Real.sin t • F.v

theorem norm_arc (F : OrthonormalFrame) (t : ℝ) : ‖F.arc t‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
  simp [arc, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
    real_inner_smul_left, real_inner_smul_right, F.norm_u, F.norm_v, F.inner_uv,
    sq_abs, Real.cos_sq_add_sin_sq]

theorem continuous_arc (F : OrthonormalFrame) : Continuous F.arc :=
  (Real.continuous_cos.smul continuous_const).add
    (Real.continuous_sin.smul continuous_const)

/-- The great-circle parametrization regarded as a sphere-valued map. -/
def sphereArc (F : OrthonormalFrame) (t : ℝ) : UnitSphere :=
  ⟨F.arc t, by simpa only [Metric.mem_sphere, dist_zero_right] using F.norm_arc t⟩

@[simp] theorem coe_sphereArc (F : OrthonormalFrame) (t : ℝ) :
    (F.sphereArc t : E3) = F.arc t := rfl

theorem continuous_sphereArc (F : OrthonormalFrame) : Continuous F.sphereArc :=
  F.continuous_arc.subtype_mk _

@[simp] theorem arc_zero (F : OrthonormalFrame) : F.arc 0 = F.u := by
  simp [arc]

@[simp] theorem arc_pi (F : OrthonormalFrame) : F.arc Real.pi = -F.u := by
  simp [arc]

theorem hasDerivAt_arc (F : OrthonormalFrame) (t : ℝ) :
    HasDerivAt F.arc (-Real.sin t • F.u + Real.cos t • F.v) t :=
  ((Real.hasDerivAt_cos t).smul_const F.u).add
    ((Real.hasDerivAt_sin t).smul_const F.v)

theorem norm_arc_derivative (F : OrthonormalFrame) (t : ℝ) :
    ‖-Real.sin t • F.u + Real.cos t • F.v‖ = 1 := by
  simpa only [arc, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] using
    F.norm_arc (t + Real.pi / 2)

theorem angle_arc_zero (F : OrthonormalFrame) {t : ℝ}
    (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) :
    InnerProductGeometry.angle (F.arc 0) (F.arc t) = t := by
  rw [arc_zero, InnerProductGeometry.angle]
  simp only [F.norm_u, F.norm_arc, one_mul, div_one]
  rw [arc, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_self_eq_one_of_norm_eq_one F.norm_u, F.inner_uv, mul_one, mul_zero, add_zero]
  exact Real.arccos_cos ht0 htpi

end OrthonormalFrame

/-- The open longitude-height parameter rectangle. -/
def longitudeHeightDomain : Set (ℝ × ℝ) :=
  Ioo 0 (2 * Real.pi) ×ˢ Ioo (-1) 1

theorem isOpen_longitudeHeightDomain : IsOpen longitudeHeightDomain :=
  isOpen_Ioo.prod isOpen_Ioo

/-- The radial factor at height `z`. -/
def horizontalRadius (z : ℝ) : ℝ := Real.sqrt (1 - z ^ 2)

theorem horizontalRadius_pos {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    0 < horizontalRadius z := by
  apply Real.sqrt_pos.mpr
  nlinarith [mul_pos (sub_pos.mpr hz.2) (show 0 < 1 + z by linarith [hz.1])]

theorem horizontalRadius_sq {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    horizontalRadius z ^ 2 = 1 - z ^ 2 := by
  apply Real.sq_sqrt
  nlinarith [mul_nonneg (sub_nonneg.mpr hz.2)
    (show 0 ≤ 1 + z by linarith [hz.1])]

/-- Sphere coordinates before restricting the parameter domain. -/
def sphereChart (q : ℝ × ℝ) : E3 :=
  vec3 (horizontalRadius q.2 * Real.cos q.1)
    (horizontalRadius q.2 * Real.sin q.1) q.2

/-- Coordinates on the unit-radius cylinder. -/
def cylinderChart (q : ℝ × ℝ) : E3 :=
  vec3 (Real.cos q.1) (Real.sin q.1) q.2

theorem sphereChart_norm {q : ℝ × ℝ} (hq : q ∈ longitudeHeightDomain) :
    ‖sphereChart q‖ = 1 := by
  have hz : q.2 ∈ Icc (-1 : ℝ) 1 := ⟨hq.2.1.le, hq.2.2.le⟩
  have hrad := horizontalRadius_sq hz
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
  rw [sphereChart, norm_sq_vec3]
  calc
    (horizontalRadius q.2 * Real.cos q.1) ^ 2 +
        (horizontalRadius q.2 * Real.sin q.1) ^ 2 + q.2 ^ 2 =
        horizontalRadius q.2 ^ 2 * (Real.cos q.1 ^ 2 + Real.sin q.1 ^ 2) + q.2 ^ 2 := by
      ring
    _ = 1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one, hrad]; ring

/-- The sphere with the nonnegative-x meridian removed. -/
def sphereChartTarget : Set UnitSphere :=
  {p | (p : E3) 0 < 0 ∨ (p : E3) 1 ≠ 0}

/-- The open cylinder band. -/
def cylinderBand : Set E3 :=
  {p | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 ∈ Ioo (-1 : ℝ) 1}

/-- The cylinder band with the positive-x generator removed. -/
def cylinderChartTarget : Set E3 :=
  {p | p ∈ cylinderBand ∧ (p 0 < 0 ∨ p 1 ≠ 0)}

/-- Longitude in `(0, 2π)` on the complement of the nonnegative-x meridian. -/
def longitude (x y : ℝ) : ℝ :=
  Real.pi + Complex.arg (-(⟨x, y⟩ : ℂ))

/-- The proposed inverse in longitude-height coordinates. -/
def longitudeHeightInverse (p : E3) : ℝ × ℝ :=
  (longitude (p 0) (p 1), p 2)

theorem neg_complex_mem_slitPlane {x y : ℝ} (h : x < 0 ∨ y ≠ 0) :
    -(⟨x, y⟩ : ℂ) ∈ Complex.slitPlane := by
  simpa [Complex.mem_slitPlane_iff] using h

theorem longitude_mem_Ioo {x y : ℝ} (h : x < 0 ∨ y ≠ 0) :
    longitude x y ∈ Ioo 0 (2 * Real.pi) := by
  have hl := Complex.neg_pi_lt_arg (-(⟨x, y⟩ : ℂ))
  have hu : Complex.arg (-(⟨x, y⟩ : ℂ)) < Real.pi := by
    apply Complex.arg_lt_pi_iff.mpr
    rcases h with hx | hy
    · left
      simpa using (neg_pos.mpr hx).le
    · right
      simpa using hy
  constructor <;> dsimp [longitude] <;> linarith

theorem norm_mul_cos_longitude (x y : ℝ) :
    ‖(⟨x, y⟩ : ℂ)‖ * Real.cos (longitude x y) = x := by
  have h := Complex.norm_mul_cos_arg (-(⟨x, y⟩ : ℂ))
  simp only [norm_neg, Complex.neg_re] at h
  simp only [longitude, Real.cos_add, Real.cos_pi, Real.sin_pi, zero_mul,
    sub_zero, neg_one_mul]
  nlinarith

theorem norm_mul_sin_longitude (x y : ℝ) :
    ‖(⟨x, y⟩ : ℂ)‖ * Real.sin (longitude x y) = y := by
  have h := Complex.norm_mul_sin_arg (-(⟨x, y⟩ : ℂ))
  simp only [norm_neg, Complex.neg_im] at h
  simp only [longitude, Real.sin_add, Real.cos_pi, Real.sin_pi, zero_mul,
    zero_add]
  nlinarith

theorem longitude_polar {ρ τ : ℝ} (hρ : 0 < ρ)
    (hτ : τ ∈ Ioo 0 (2 * Real.pi)) :
    longitude (ρ * Real.cos τ) (ρ * Real.sin τ) = τ := by
  have hangle : τ - Real.pi ∈ Ioc (-Real.pi) Real.pi := by
    constructor <;> linarith [hτ.1, hτ.2]
  have heq : -(⟨ρ * Real.cos τ, ρ * Real.sin τ⟩ : ℂ) =
      (ρ : ℂ) * (Complex.cos ((τ - Real.pi : ℝ) : ℂ) +
        Complex.sin ((τ - Real.pi : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext <;> simp [Real.cos_sub_pi, Real.sin_sub_pi, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  rw [longitude, heq, Complex.arg_mul_cos_add_sin_mul_I hρ hangle]
  ring

theorem polar_mem_cut_complement {ρ τ : ℝ} (hρ : 0 < ρ)
    (hτ : τ ∈ Ioo 0 (2 * Real.pi)) :
    ρ * Real.cos τ < 0 ∨ ρ * Real.sin τ ≠ 0 := by
  rcases lt_trichotomy τ Real.pi with hlt | rfl | hgt
  · right
    exact mul_ne_zero hρ.ne' (Real.sin_pos_of_pos_of_lt_pi hτ.1 hlt).ne'
  · left
    simpa using (neg_neg_of_pos hρ)
  · right
    have hs := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hgt)
      (show τ - Real.pi < Real.pi by linarith [hτ.2])
    rw [Real.sin_sub_pi] at hs
    exact mul_ne_zero hρ.ne' (neg_pos.mp hs).ne

theorem longitudeHeightInverse_sphereChart {q : ℝ × ℝ}
    (hq : q ∈ longitudeHeightDomain) :
    longitudeHeightInverse (sphereChart q) = q := by
  apply Prod.ext
  · exact longitude_polar (horizontalRadius_pos hq.2) hq.1
  · rfl

theorem longitudeHeightInverse_cylinderChart {q : ℝ × ℝ}
    (hq : q ∈ longitudeHeightDomain) :
    longitudeHeightInverse (cylinderChart q) = q := by
  apply Prod.ext
  · simpa [longitudeHeightInverse, cylinderChart] using
      (longitude_polar (ρ := 1) zero_lt_one hq.1)
  · rfl

theorem sphereChart_injOn : Set.InjOn sphereChart longitudeHeightDomain := by
  intro p hp q hq h
  have := congrArg longitudeHeightInverse h
  simpa only [longitudeHeightInverse_sphereChart hp,
    longitudeHeightInverse_sphereChart hq] using this

theorem cylinderChart_injOn : Set.InjOn cylinderChart longitudeHeightDomain := by
  intro p hp q hq h
  have := congrArg longitudeHeightInverse h
  simpa only [longitudeHeightInverse_cylinderChart hp,
    longitudeHeightInverse_cylinderChart hq] using this

theorem continuous_sphereChart : Continuous sphereChart := by
  unfold sphereChart vec3 horizontalRadius
  fun_prop

theorem continuous_cylinderChart : Continuous cylinderChart := by
  unfold cylinderChart vec3
  fun_prop

@[simp] theorem vec3_coordinates (p : E3) : vec3 (p 0) (p 1) (p 2) = p := by
  ext i
  fin_cases i <;> rfl

theorem unitSphere_height_mem_Ioo (p : UnitSphere) (hp : p ∈ sphereChartTarget) :
    (p : E3) 2 ∈ Ioo (-1 : ℝ) 1 := by
  have hn := norm_sq_coordinates (p : E3)
  simp only [sphere_norm, one_pow] at hn
  have hxy : 0 < (p : E3) 0 ^ 2 + (p : E3) 1 ^ 2 := by
    rcases hp with hx | hy
    · nlinarith [sq_pos_of_ne_zero hx.ne, sq_nonneg ((p : E3) 1)]
    · nlinarith [sq_pos_of_ne_zero hy, sq_nonneg ((p : E3) 0)]
  constructor <;> nlinarith [sq_nonneg ((p : E3) 2 + 1), sq_nonneg ((p : E3) 2 - 1)]

theorem unitSphere_horizontalRadius (p : UnitSphere) :
    horizontalRadius ((p : E3) 2) = ‖(⟨(p : E3) 0, (p : E3) 1⟩ : ℂ)‖ := by
  have hn := norm_sq_coordinates (p : E3)
  simp only [sphere_norm, one_pow] at hn
  rw [horizontalRadius, Complex.norm_def]
  congr 1
  simp only [Complex.normSq_apply]
  nlinarith

theorem sphereChart_longitudeHeightInverse (p : UnitSphere) :
    sphereChart (longitudeHeightInverse (p : E3)) = (p : E3) := by
  change vec3 (horizontalRadius ((p : E3) 2) *
      Real.cos (longitude ((p : E3) 0) ((p : E3) 1)))
    (horizontalRadius ((p : E3) 2) *
      Real.sin (longitude ((p : E3) 0) ((p : E3) 1))) ((p : E3) 2) = _
  rw [unitSphere_horizontalRadius, norm_mul_cos_longitude,
    norm_mul_sin_longitude, vec3_coordinates]

theorem sphereChart_mapsTo :
    MapsTo sphereChart longitudeHeightDomain
      {p : E3 | ‖p‖ = 1 ∧ (p 0 < 0 ∨ p 1 ≠ 0)} := by
  intro q hq
  exact ⟨sphereChart_norm hq, polar_mem_cut_complement (horizontalRadius_pos hq.2) hq.1⟩

theorem sphereChart_image :
    sphereChart '' longitudeHeightDomain =
      {p : E3 | ‖p‖ = 1 ∧ (p 0 < 0 ∨ p 1 ≠ 0)} := by
  apply Set.Subset.antisymm
  · exact Set.image_subset_iff.mpr sphereChart_mapsTo
  · intro p hp
    let pS : UnitSphere := ⟨p, by simpa only [Metric.mem_sphere, dist_zero_right] using hp.1⟩
    refine ⟨longitudeHeightInverse p, ?_, sphereChart_longitudeHeightInverse pS⟩
    exact ⟨longitude_mem_Ioo hp.2, unitSphere_height_mem_Ioo pS hp.2⟩

theorem continuousOn_longitudeHeightInverse :
    ContinuousOn longitudeHeightInverse {p : E3 | p 0 < 0 ∨ p 1 ≠ 0} := by
  intro p hp
  apply ContinuousAt.continuousWithinAt
  have heq : (fun q : E3 => -(⟨q 0, q 1⟩ : ℂ)) =
      (fun q : E3 => -((q 0 : ℂ) + (q 1 : ℂ) * Complex.I)) := by
    funext q
    congr 1
    apply Complex.ext <;> simp
  have hc : ContinuousAt (fun q : E3 => -(⟨q 0, q 1⟩ : ℂ)) p := by
    rw [heq]
    fun_prop
  have harg : ContinuousAt (fun q : E3 =>
      Complex.arg (-(⟨q 0, q 1⟩ : ℂ))) p :=
    (Complex.continuousAt_arg (neg_complex_mem_slitPlane hp)).comp' (f := fun q : E3 => -(⟨q 0, q 1⟩ : ℂ)) hc
  exact (continuousAt_const.add harg).prodMk (by fun_prop)

/-- The longitude-height chart, with its actual geometric target. -/
def sphereLongitudeHeightHomeomorph :
    longitudeHeightDomain ≃ₜ sphereChartTarget where
  toFun q := ⟨⟨sphereChart q, by
    simpa only [Metric.mem_sphere, dist_zero_right] using sphereChart_norm q.property⟩,
      (sphereChart_mapsTo q.property).2⟩
  invFun p := ⟨longitudeHeightInverse (p.val : E3),
    longitude_mem_Ioo p.property, unitSphere_height_mem_Ioo p.val p.property⟩
  left_inv q := by
    apply Subtype.ext
    exact longitudeHeightInverse_sphereChart q.property
  right_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    exact sphereChart_longitudeHeightInverse p.val
  continuous_toFun := by
    have hc : Continuous (fun q : longitudeHeightDomain =>
        (⟨sphereChart q, by
          simpa only [Metric.mem_sphere, dist_zero_right] using
            sphereChart_norm q.property⟩ : UnitSphere)) :=
      (continuous_sphereChart.comp continuous_subtype_val).subtype_mk _
    exact hc.subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuousOn_longitudeHeightInverse.comp_continuous
    · exact continuous_subtype_val.comp continuous_subtype_val
    · intro p
      exact p.property

theorem cylinderChart_mapsTo :
    MapsTo cylinderChart longitudeHeightDomain cylinderChartTarget := by
  intro q hq
  refine ⟨⟨?_, hq.2⟩, ?_⟩
  · exact Real.cos_sq_add_sin_sq q.1
  · simpa [cylinderChart] using (polar_mem_cut_complement (ρ := 1) zero_lt_one hq.1)

theorem cylinderBand_horizontal_norm {p : E3} (hp : p ∈ cylinderBand) :
    ‖(⟨p 0, p 1⟩ : ℂ)‖ = 1 := by
  rw [Complex.norm_def]
  have hsq : Complex.normSq (⟨p 0, p 1⟩ : ℂ) = 1 := by
    simpa [Complex.normSq_apply, pow_two] using hp.1
  rw [hsq]
  exact Real.sqrt_one

theorem cylinderChart_longitudeHeightInverse {p : E3} (hp : p ∈ cylinderBand) :
    cylinderChart (longitudeHeightInverse p) = p := by
  have hc := norm_mul_cos_longitude (p 0) (p 1)
  have hs := norm_mul_sin_longitude (p 0) (p 1)
  rw [cylinderBand_horizontal_norm hp, one_mul] at hc hs
  change vec3 (Real.cos (longitude (p 0) (p 1)))
    (Real.sin (longitude (p 0) (p 1))) (p 2) = p
  rw [hc, hs, vec3_coordinates]

theorem cylinderChart_image :
    cylinderChart '' longitudeHeightDomain = cylinderChartTarget := by
  apply Set.Subset.antisymm
  · exact Set.image_subset_iff.mpr cylinderChart_mapsTo
  · intro p hp
    exact ⟨longitudeHeightInverse p, ⟨longitude_mem_Ioo hp.2, hp.1.2⟩,
      cylinderChart_longitudeHeightInverse hp.1⟩

/-- The cylinder longitude-height chart, including a concrete inverse. -/
def cylinderLongitudeHeightHomeomorph :
    longitudeHeightDomain ≃ₜ cylinderChartTarget where
  toFun q := ⟨cylinderChart q, cylinderChart_mapsTo q.property⟩
  invFun p := ⟨longitudeHeightInverse p, longitude_mem_Ioo p.property.2, p.property.1.2⟩
  left_inv q := by
    apply Subtype.ext
    exact longitudeHeightInverse_cylinderChart q.property
  right_inv p := by
    apply Subtype.ext
    exact cylinderChart_longitudeHeightInverse p.property.1
  continuous_toFun := (continuous_cylinderChart.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuousOn_longitudeHeightInverse.comp_continuous continuous_subtype_val
    intro p
    exact p.property.2

def cylinderFullDomain : Set (ℝ × ℝ) := Ioo 0 (2 * Real.pi) ×ˢ univ

def cylinderFullTarget : Set E3 :=
  {p | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ (p 0 < 0 ∨ p 1 ≠ 0)}

theorem cylinderFull_horizontal_norm {p : E3} (hp : p 0 ^ 2 + p 1 ^ 2 = 1) :
    ‖(⟨p 0, p 1⟩ : ℂ)‖ = 1 := by
  rw [Complex.norm_def]
  have hsq : Complex.normSq (⟨p 0, p 1⟩ : ℂ) = 1 := by
    simpa [Complex.normSq_apply, pow_two] using hp
  rw [hsq]
  exact Real.sqrt_one

theorem cylinderFullChart_inverse {p : E3} (hp : p 0 ^ 2 + p 1 ^ 2 = 1) :
    cylinderChart (longitudeHeightInverse p) = p := by
  have hc := norm_mul_cos_longitude (p 0) (p 1)
  have hs := norm_mul_sin_longitude (p 0) (p 1)
  rw [cylinderFull_horizontal_norm hp, one_mul] at hc hs
  change vec3 (Real.cos (longitude (p 0) (p 1)))
    (Real.sin (longitude (p 0) (p 1))) (p 2) = p
  rw [hc, hs, vec3_coordinates]

theorem cylinderFull_inverse_chart {q : ℝ × ℝ} (hq : q ∈ cylinderFullDomain) :
    longitudeHeightInverse (cylinderChart q) = q := by
  apply Prod.ext
  · simpa [longitudeHeightInverse, cylinderChart] using
      (longitude_polar (ρ := 1) zero_lt_one hq.1)
  · rfl

theorem cylinderFullChart_mapsTo :
    MapsTo cylinderChart cylinderFullDomain cylinderFullTarget := by
  intro q hq
  refine ⟨Real.cos_sq_add_sin_sq q.1, ?_⟩
  simpa [cylinderChart] using (polar_mem_cut_complement (ρ := 1) zero_lt_one hq.1)

def cylinderFullLongitudeHeightHomeomorph :
    cylinderFullDomain ≃ₜ cylinderFullTarget where
  toFun q := ⟨cylinderChart q, cylinderFullChart_mapsTo q.property⟩
  invFun p := ⟨longitudeHeightInverse p, longitude_mem_Ioo p.property.2, mem_univ _⟩
  left_inv q := by
    apply Subtype.ext
    exact cylinderFull_inverse_chart q.property
  right_inv p := by
    apply Subtype.ext
    exact cylinderFullChart_inverse p.property.1
  continuous_toFun := (continuous_cylinderChart.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuousOn_longitudeHeightInverse.comp_continuous continuous_subtype_val
    intro p
    exact p.property.2

theorem cylinderFullChart_image :
    cylinderChart '' cylinderFullDomain = cylinderFullTarget := by
  apply Set.Subset.antisymm
  · exact Set.image_subset_iff.mpr cylinderFullChart_mapsTo
  · intro p hp
    exact ⟨longitudeHeightInverse p, ⟨longitude_mem_Ioo hp.2, mem_univ _⟩,
      cylinderFullChart_inverse hp.1⟩

def longitudeHeightDomainRadius (r : ℝ) : Set (ℝ × ℝ) :=
  Ioo 0 (2 * Real.pi) ×ˢ Ioo (-r) r

def cylinderChartRadius (r : ℝ) (q : ℝ × ℝ) : E3 :=
  vec3 (r * Real.cos q.1) (r * Real.sin q.1) q.2

def sphereChartRadius (r : ℝ) (q : ℝ × ℝ) : E3 :=
  r • sphereChart (q.1, q.2 / r)

theorem normalized_height_mem {r : ℝ} (hr : 0 < r) {z : ℝ}
    (hz : z ∈ Ioo (-r) r) : z / r ∈ Ioo (-1 : ℝ) 1 := by
  constructor
  · exact (lt_div_iff₀ hr).mpr (by simpa using hz.1)
  · exact (div_lt_iff₀ hr).mpr (by simpa using hz.2)

def longitudeHeightScaleHomeomorph (r : ℝ) (hr : 0 < r) :
    longitudeHeightDomainRadius r ≃ₜ longitudeHeightDomain where
  toFun q := ⟨(q.val.1, q.val.2 / r), q.property.1,
    normalized_height_mem hr q.property.2⟩
  invFun q := ⟨(q.val.1, r * q.val.2), q.property.1, by
    constructor <;> nlinarith [q.property.2.1, q.property.2.2]⟩
  left_inv q := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change r * (q.val.2 / r) = q.val.2
      field_simp
  right_inv q := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change (r * q.val.2) / r = q.val.2
      field_simp
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  continuous_invFun := by apply Continuous.subtype_mk; fun_prop

theorem cylinderChartRadius_eq_scale (r : ℝ) (hr : r ≠ 0) (q : ℝ × ℝ) :
    cylinderChartRadius r q = r • cylinderChart (q.1, q.2 / r) := by
  ext i
  fin_cases i <;> simp [cylinderChartRadius, cylinderChart, vec3]; field_simp

theorem sphereChartRadius_norm {r : ℝ} (hr : 0 < r) {q : ℝ × ℝ}
    (hq : q ∈ longitudeHeightDomainRadius r) : ‖sphereChartRadius r q‖ = r := by
  have hn := sphereChart_norm (q := (q.1, q.2/r))
    (show (q.1,q.2/r) ∈ longitudeHeightDomain from ⟨hq.1, normalized_height_mem hr hq.2⟩)
  simp [sphereChartRadius, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hn]

theorem sphereChartRadius_height {r : ℝ} (hr : r ≠ 0) (q : ℝ × ℝ) :
    sphereChartRadius r q 2 = q.2 := by
  simp [sphereChartRadius, sphereChart]
  field_simp

theorem cylinderChartRadius_equation (r : ℝ) (q : ℝ × ℝ) :
    (cylinderChartRadius r q 0)^2 + (cylinderChartRadius r q 1)^2 = r^2 := by
  change (r * Real.cos q.1)^2 + (r * Real.sin q.1)^2 = r^2
  nlinarith [Real.cos_sq_add_sin_sq q.1]

theorem vec3_eq_basis (x y z : ℝ) :
    vec3 x y z = x • vec3 1 0 0 + y • vec3 0 1 0 + z • vec3 0 0 1 := by
  ext i
  fin_cases i <;> simp [vec3]

theorem hasDerivAt_vec3 {f g h : ℝ → ℝ} {df dg dh t : ℝ}
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) (hh : HasDerivAt h dh t) :
    HasDerivAt (fun t => vec3 (f t) (g t) (h t)) (vec3 df dg dh) t := by
  rw [show (fun t => vec3 (f t) (g t) (h t)) =
      (fun t => f t • vec3 1 0 0 + g t • vec3 0 1 0 + h t • vec3 0 0 1) from
        funext fun t => vec3_eq_basis (f t) (g t) (h t), vec3_eq_basis df dg dh]
  exact ((hf.smul_const _).add (hg.smul_const _)).add (hh.smul_const _)

theorem hasDerivAt_horizontalRadius {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt horizontalRadius (-z / horizontalRadius z) z := by
  have hpos : 0 < 1 - z^2 := by
    nlinarith [mul_pos (sub_pos.mpr hz.2) (show 0 < 1+z by linarith [hz.1])]
  have hd := ((hasDerivAt_id z).pow 2).const_sub 1
  have hs := hd.sqrt hpos.ne'
  change HasDerivAt (fun y => Real.sqrt (1-y^2)) (-z / Real.sqrt (1-z^2)) z
  convert hs using 1
  · rfl
  · simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, mul_one]
    ring

theorem hasDerivAt_sphereChart_longitude (τ z : ℝ) :
    HasDerivAt (fun t => sphereChart (t,z))
      (vec3 (-horizontalRadius z * Real.sin τ)
        (horizontalRadius z * Real.cos τ) 0) τ := by
  apply hasDerivAt_vec3
  · convert (Real.hasDerivAt_cos τ).const_mul (horizontalRadius z) using 1; ring
  · exact (Real.hasDerivAt_sin τ).const_mul (horizontalRadius z)
  · exact hasDerivAt_const τ z

theorem hasDerivAt_sphereChart_height (τ z : ℝ) (hz : z ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun h => sphereChart (τ,h))
      (vec3 ((-z / horizontalRadius z) * Real.cos τ)
        ((-z / horizontalRadius z) * Real.sin τ) 1) z := by
  simpa only [sphereChart, id_eq] using
    (hasDerivAt_vec3 ((hasDerivAt_horizontalRadius hz).mul_const (Real.cos τ))
      ((hasDerivAt_horizontalRadius hz).mul_const (Real.sin τ)) (hasDerivAt_id z))

/-- Differentiating a three-coordinate Euclidean vector. -/
theorem hasFDerivAt_vec3 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g h : V → ℝ} {df dg dh : V →L[ℝ] ℝ} {q : V}
    (hf : HasFDerivAt f df q) (hg : HasFDerivAt g dg q) (hh : HasFDerivAt h dh q) :
    HasFDerivAt (fun q => vec3 (f q) (g q) (h q))
      (df.smulRight (vec3 1 0 0) + dg.smulRight (vec3 0 1 0) +
        dh.smulRight (vec3 0 0 1)) q := by
  rw [show (fun q => vec3 (f q) (g q) (h q)) =
      (fun q => f q • vec3 1 0 0 + g q • vec3 0 1 0 + h q • vec3 0 0 1) from
        funext fun q => vec3_eq_basis (f q) (g q) (h q)]
  exact ((hf.smul_const _).add (hg.smul_const _)).add (hh.smul_const _)

def sphereChartDeriv (q : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] E3 :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
      (vec3 (-horizontalRadius q.2 * Real.sin q.1)
        (horizontalRadius q.2 * Real.cos q.1) 0) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
      (vec3 ((-q.2 / horizontalRadius q.2) * Real.cos q.1)
        ((-q.2 / horizontalRadius q.2) * Real.sin q.1) 1)

theorem hasFDerivAt_sphereChart {q : ℝ × ℝ} (hq : q.2 ∈ Ioo (-1 : ℝ) 1) :
    HasFDerivAt sphereChart (sphereChartDeriv q) q := by
  have hρ := (hasDerivAt_horizontalRadius hq).comp_hasFDerivAt q
    (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
  have hc := (Real.hasDerivAt_cos q.1).comp_hasFDerivAt q
    (hasFDerivAt_fst (𝕜 := ℝ) (p := q))
  have hs := (Real.hasDerivAt_sin q.1).comp_hasFDerivAt q
    (hasFDerivAt_fst (𝕜 := ℝ) (p := q))
  have hd := hasFDerivAt_vec3 (hρ.mul hc) (hρ.mul hs)
    (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
  convert hd using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro w
    ext i
    fin_cases i <;> simp [sphereChartDeriv, vec3] <;> ring







end SphericalGeometry




