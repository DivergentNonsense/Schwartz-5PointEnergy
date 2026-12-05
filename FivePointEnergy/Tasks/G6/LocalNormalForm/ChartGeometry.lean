module

public import FivePointEnergy.Tasks.G6.LocalNormalForm.Comparison
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Stereographic distance bounds and the perturbed equatorial frame. -/

open scoped InnerProductSpace

set_option Elab.async false

@[expose] public section

namespace FivePointEnergy.Tasks.G6.LocalNormalForm

open FivePointEnergy.TaskStatements.G6

/-- Transfer squared endpoint information through the stereographic chord identity. -/
theorem stereo_dist_le (p q : Plane) {Dp Dq M L : ℝ} (hDq : 0 ≤ Dq)
    (hp : Dp ≤ 1 + ‖p‖ ^ 2) (hq : Dq ≤ 1 + ‖q‖ ^ 2) (hM : dist p q ^ 2 ≤ M)
    (hL : 0 ≤ L) (hML : 4 * M ≤ L ^ 2 * (Dp * Dq)) :
    ‖(inverseStereo p : E3) - (inverseStereo q : E3)‖ ≤ L := by
  have hden : Dp * Dq ≤ (1 + ‖p‖ ^ 2) * (1 + ‖q‖ ^ 2) :=
    mul_le_mul hp hq hDq (by positivity)
  have hquot : ‖(inverseStereo p : E3) - (inverseStereo q : E3)‖ ^ 2 =
      4 * dist p q ^ 2 / ((1 + ‖p‖ ^ 2) * (1 + ‖q‖ ^ 2)) := by
    have h := chordSq_inverseStereo p q
    rw [chordSq, dist_eq_norm] at h
    exact h
  apply (sq_le_sq₀ (norm_nonneg _) hL).mp
  rw [hquot, div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hM (by norm_num : (0 : ℝ) ≤ 4)).trans
    (hML.trans (mul_le_mul_of_nonneg_left hden (sq_nonneg L)))

/-- The difference between two chord bases is at most twice the sum of the two point displacements. -/
theorem abs_base_sub_le {a b a₀ b₀ : E3} (ha₀ : ‖a₀‖ = 1) (hb : ‖b‖ = 1) :
    |base a b - base a₀ b₀| ≤ 2 * (‖a - a₀‖ + ‖b - b₀‖) := by
  have eq : base a b - base a₀ b₀ = 2 * (⟪a - a₀, b⟫_ℝ + ⟪a₀, b - b₀⟫_ℝ) := by
    unfold base
    simp only [inner_sub_left, inner_sub_right]
    ring
  rw [eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h₁ := abs_real_inner_le_norm (a - a₀) b
  have h₂ := abs_real_inner_le_norm a₀ (b - b₀)
  rw [hb, mul_one] at h₁
  rw [ha₀, one_mul] at h₂
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

/-- Orthogonal projection of a centroid onto the equatorial plane. -/
theorem centroid_decomposition (Q e : E3) (he : ‖e‖ = 1) :
    let d := ⟪Q, e⟫_ℝ
    let w := Q - d • e
    Q = w + d • e ∧ ⟪w, e⟫_ℝ = 0 := by
  dsimp only
  constructor
  · abel
  · rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
    ring

/-- A near-antipodal axis has a stable normalized direction. -/
theorem PoleAxis.direction_dist_le {a b e₀ : E3} {s : PoleAxis a b} (he₀ : ‖e₀‖ = 1)
    {h : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1 / 16)
    (ha : ‖a - e₀‖ ≤ 21 / 20 * h) (hb : ‖b + e₀‖ ≤ 3 / 2 * h) :
    ‖s.direction - e₀‖ ≤ 7 / 5 * h := by
  let e := s.direction
  let r := s.halfLength
  have ha' : a - b = (2 * r) • e := by
    calc a - b = (s.midpoint + r • e) - (s.midpoint - r • e) := congrArg₂ (· - ·) s.left_eq s.right_eq
    _ = _ := by module
  have herr : ‖(2 * r) • e - (2 : ℝ) • e₀‖ ≤ 51 / 20 * h := by
    rw [← ha', show a - b - (2 : ℝ) • e₀ = (a - e₀) + -(b + e₀) by module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    linarith only [ha,hb]
  have hr := s.halfLength_pos
  have hrlo : 2 - 51 / 20 * h ≤ 2 * r := by
    have hh1 : ‖(2 : ℝ) • e₀ - (2 * r) • e‖ ≤ 51 / 20 * h := by
      rw [norm_sub_rev]
      exact herr
    have htri : ‖(2 : ℝ) • e₀‖ ≤ ‖(2 : ℝ) • e₀ - (2 * r) • e‖ + ‖(2 * r) • e‖ := by
      convert norm_add_le ((2 : ℝ) • e₀ - (2 * r) • e) ((2 * r) • e) using 2 <;> abel
    rw [norm_smul, norm_smul, he₀, s.direction_unit, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * r)] at htri
    linarith only [htri, hh1]
  have hs : ‖(2 * r) • e - (2 : ℝ) • e₀‖ ^ 2 = (2 * r - 2) ^ 2 + 4 * r * ‖e - e₀‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
      norm_smul, norm_smul, s.direction_unit, he₀, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
    ring
  have hupper := pow_le_pow_left₀ (norm_nonneg _) herr 2
  rw [hs] at hupper
  have hconst : (51 / 20 : ℝ) ^ 2 ≤ 4 * r * (7 / 5)^2 := by
    nlinarith only [hrlo,hh']
  have hconst' := mul_le_mul_of_nonneg_right hconst (sq_nonneg h)
  have hb' : 4 * r * ‖e - e₀‖ ^ 2 ≤ 4 * r * (7 / 5 * h) ^ 2 := by
    nlinarith only [hupper,hconst',sq_nonneg (2 * r - 2)]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  exact le_of_mul_le_mul_left hb' (by positivity)


/-- The equilateral reference ring, perpendicular to its reference axis. -/
structure EquilateralReference (e x y z : E3) : Prop where
  axisUnit : ‖e‖ = 1
  ringUnit : ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖z‖ = 1
  orthogonal : ⟪e, x⟫_ℝ = 0 ∧ ⟪e, y⟫_ℝ = 0 ∧ ⟪e, z⟫_ℝ = 0
  ringBase : base x y = 1 ∧ base x z = 1 ∧ base y z = 1
  centroid : x + y + z = 0
  frame : ∀ v : E3, dotSquareSum x y z v = (3 / 2) * (‖v‖ ^ 2 - ⟪e, v⟫_ℝ ^ 2)

private theorem abs_axial_le {x x₀ e e₀ : E3} (hx₀ : ‖x₀‖ = 1) (he : ‖e‖ = 1)
    (h₀ : ⟪e₀, x₀⟫_ℝ = 0) : |⟪x, e⟫_ℝ| ≤ ‖x - x₀‖ + ‖e - e₀‖ := by
  have h₀' : ⟪x₀, e₀⟫_ℝ = 0 := by simpa only [real_inner_comm x₀ e₀] using h₀
  have heq : ⟪x, e⟫_ℝ = ⟪x - x₀, e⟫_ℝ + ⟪x₀, e - e₀⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right, h₀']
    ring
  rw [heq]
  have h₁ := abs_real_inner_le_norm (x - x₀) e
  have h₂ := abs_real_inner_le_norm x₀ (e - e₀)
  rw [he, mul_one] at h₁
  rw [hx₀, one_mul] at h₂
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

private theorem cross_pair_of_dist {a b q q₀ e₀ : E3} {h : ℝ} (hh : 0 ≤ h)
    (he₀ : ‖e₀‖ = 1) (hq : ‖q‖ = 1) (horth : ⟪e₀, q₀⟫_ℝ = 0)
    (haNear : ‖a - e₀‖ ≤ 21 / 20 * h) (hbNear : ‖b + e₀‖ ≤ 3 / 2 * h)
    (hqNear : ‖q - q₀‖ ≤ 11 / 5 * h) : cubeLoCross h ≤ base a q ∧ cubeLoCross h ≤ base b q := by
  have hu : base e₀ q₀ = 2 := by simp [base,horth]
  have hv : base (-e₀) q₀ = 2 := by simp [base,horth]
  have h₁ := abs_base_sub_le (a := a) (a₀ := e₀) (b₀ := q₀) he₀ hq
  have h₂ := abs_base_sub_le (a := b) (a₀ := -e₀) (b₀ := q₀) (by simpa using he₀) hq
  rw [hu] at h₁
  rw [hv, sub_neg_eq_add] at h₂
  obtain h₁' := (abs_le.mp h₁).1
  obtain h₂' := (abs_le.mp h₂).1
  unfold cubeLoCross
  exact ⟨by linarith only [h₁',haNear,hqNear,hh], by linarith only [h₂',hbNear,hqNear]⟩

private theorem ring_pair_of_dist {x y x₀ y₀ : E3} {h : ℝ}
    (hx₀ : ‖x₀‖ = 1) (hy : ‖y‖ = 1) (hbase : base x₀ y₀ = 1)
    (hx : ‖x - x₀‖ ≤ 11 / 5 * h) (hy' : ‖y - y₀‖ ≤ 11 / 5 * h) :
    cubeLoRing h ≤ base x y := by
  have h := abs_base_sub_le (a := x) (a₀ := x₀) (b₀ := y₀) hx₀ hy
  rw [hbase] at h
  have hl := (abs_le.mp h).1
  unfold cubeLoRing
  linarith only [hl,hx,hy']

/-- The shape bounds follow from sphere distances to the five reference vertices. -/
theorem shape_bounds_of_dist {a b x y z e₀ x₀ y₀ : E3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : a ≠ b) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (href : EquilateralReference e₀ x₀ y₀ z) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 16)
    (haNear : ‖a - e₀‖ ≤ 21 / 20 * h) (hbNear : ‖b + e₀‖ ≤ 3 / 2 * h)
    (hxNear : ‖x - x₀‖ ≤ 11 / 5 * h) (hyNear : ‖y - y₀‖ ≤ 11 / 5 * h) :
    let s := PoleAxis.ofUnit ha hb hab
    let Q := x + y + z
    let d := ⟪Q, s.direction⟫_ℝ
    let w := Q - d • s.direction
    ShapeBounds s x y z w d (cubeLoRing h) (cubeLoCross h) (cubeFrame h)
      (cubeHalfLengthSq h) (cubeAxial h) (cubeCentroidSq h) h := by
  let s := PoleAxis.ofUnit ha hb hab
  let e := s.direction
  let Q := x + y + z
  let d := ⟪Q, e⟫_ℝ
  let w := Q - d • e
  have hz := href.ringUnit.2.2
  have hzero : ‖z - z‖ ≤ 11 / 5 * h := by rw [sub_self, norm_zero]; positivity
  have hcent := centroid_decomposition Q e s.direction_unit
  have heNear := s.direction_dist_le href.axisUnit hh.le hh' haNear hbNear
  have heNear' : ‖e₀ - e‖ ^ 2 ≤ (7 * h / 5) ^ 2 := by
    rw [norm_sub_rev]
    convert pow_le_pow_left₀ (norm_nonneg _) heNear 2 using 1 <;> ring
  have hframe (u : E3) (hu : ⟪u, e⟫_ℝ = 0) : cubeFrame h * ‖u‖ ^ 2 ≤ dotSquareSum x y z u := by
    have hu' : ⟪e, u⟫_ℝ = 0 := by simpa only [real_inner_comm e u] using hu
    have herror : ‖x - x₀‖ ^ 2 + ‖y - y₀‖ ^ 2 + ‖z - z‖ ^ 2 ≤ 2 * (11 * h / 5) ^ 2 := by
      have h₁ := pow_le_pow_left₀ (norm_nonneg _) hxNear 2
      have h₂ := pow_le_pow_left₀ (norm_nonneg _) hyNear 2
      rw [sub_self,norm_zero]
      nlinarith only [h₁,h₂]
    exact ring_frame_of_perturbation href.frame (η := 3 * h) (by positivity) (by linarith only [hh'])
      heNear' herror u hu'
  have hmid : ‖s.midpoint‖ ≤ 51 * h / 40 := by
    change ‖(1 / 2 : ℝ) • (a + b)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      show a + b = (a - e₀) + (b + e₀) by abel]
    have h := norm_add_le (a - e₀) (b + e₀)
    linarith only [h,haNear,hbNear]
  have hR : cubeHalfLengthSq h ≤ s.halfLength ^ 2 := by
    have hmid' := pow_le_pow_left₀ (norm_nonneg _) hmid 2
    unfold cubeHalfLengthSq
    linarith only [hmid', s.norm_eq]
  have hZ : dotSquareSum x y z e ≤ cubeAxial h := by
    have axBound (v v₀ : E3) (hu : ‖v₀‖ = 1) (ho : ⟪e₀, v₀⟫_ℝ = 0) (hh₀ : ‖v - v₀‖ ≤ 11 / 5 * h) :
        ⟪v,e⟫_ℝ ^ 2 ≤ (18 * h / 5) ^ 2 := by
      rw [← sq_abs ⟪v,e⟫_ℝ]
      have hh₁ := abs_axial_le (x := v) hu s.direction_unit ho
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith only [hh₁,hh₀,heNear]) 2
    have hx' := axBound x x₀ href.ringUnit.1 href.orthogonal.1 hxNear
    have hy' := axBound y y₀ href.ringUnit.2.1 href.orthogonal.2.1 hyNear
    have hz' := abs_axial_le (x := z) hz s.direction_unit href.orthogonal.2.2
    rw [sub_self, norm_zero, zero_add] at hz'
    have hlast : ⟪z,e⟫_ℝ ^ 2 ≤ (7 * h / 5) ^ 2 := by
      rw [← sq_abs ⟪z,e⟫_ℝ]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith only [hz',heNear]) 2
    unfold dotSquareSum cubeAxial
    nlinarith only [hx',hy',hlast]
  have hQ : ‖Q‖ ^ 2 ≤ cubeCentroidSq h := by
    have heq : Q = (x - x₀) + (y - y₀) := by
      dsimp [Q]
      rw [show (x - x₀) + (y - y₀) = x + y + z - (x₀ + y₀ + z) by abel, href.centroid, sub_zero]
    rw [heq]
    exact pow_le_pow_left₀ (norm_nonneg _) (by
      have h := norm_add_le (x - x₀) (y - y₀)
      linarith only [h,hxNear,hyNear]) 2
  have hRing : cubeLoRing h ≤ base x y ∧ cubeLoRing h ≤ base x z ∧ cubeLoRing h ≤ base y z :=
    ⟨ring_pair_of_dist href.ringUnit.1 hy href.ringBase.1 hxNear hyNear,
      ring_pair_of_dist href.ringUnit.1 hz href.ringBase.2.1 hxNear hzero,
      ring_pair_of_dist href.ringUnit.2.1 hz href.ringBase.2.2 hyNear hzero⟩
  have hCross : ∀ q ∈ [x, y, z], cubeLoCross h ≤ base a q ∧ cubeLoCross h ≤ base b q := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact cross_pair_of_dist hh.le href.axisUnit hx href.orthogonal.1 haNear hbNear hxNear
    · exact cross_pair_of_dist hh.le href.axisUnit hy href.orthogonal.2.1 haNear hbNear hyNear
    · exact cross_pair_of_dist hh.le href.axisUnit hz href.orthogonal.2.2 haNear hbNear hzero
  exact ⟨⟨hx,hy,hz⟩, hcent.1, hcent.2, hframe, hR, hZ, hQ,
    by unfold cubeLoRing; linarith only [hh'], hRing,
    by unfold cubeLoCross; linarith only [hh'], hCross, hh, by linarith only [hh']⟩


/-- A strict local comparison on the verified sphere-distance neighborhood. -/
theorem groupedEnergy_gt_of_dist (p : PotentialId) {a b x y z e₀ x₀ y₀ : E3}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (href : EquilateralReference e₀ x₀ y₀ z)
    (haNear : ‖a - e₀‖ ≤ 21 / 20 * (analyticRadius p : ℝ))
    (hbNear : ‖b + e₀‖ ≤ 3 / 2 * (analyticRadius p : ℝ))
    (hxNear : ‖x - x₀‖ ≤ 11 / 5 * (analyticRadius p : ℝ))
    (hyNear : ‖y - y₀‖ ≤ 11 / 5 * (analyticRadius p : ℝ))
    (hne : let s := PoleAxis.ofUnit ha hb hab
      let Q := x + y + z
      let d := ⟪Q, s.direction⟫_ℝ
      let w := Q - d • s.direction
      ‖s.midpoint‖ ≠ 0 ∨ ‖w‖ ≠ 0 ∨ dotSquareSum x y z s.direction ≠ 0) :
    energy p.potential tbp < groupedEnergy p a b x y z := by
  have h := shape_bounds_of_dist ha hb hab hx hy href (analyticRadius_pos p) (analyticRadius_le p)
    haNear hbNear hxNear hyNear
  obtain ⟨hA,hD,hdet⟩ := analyticRadius_coefficients p
  exact groupedEnergy_gt p h hA hD hdet hne

end FivePointEnergy.Tasks.G6.LocalNormalForm
