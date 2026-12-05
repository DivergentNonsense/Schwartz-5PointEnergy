module

public import FivePointEnergy.Tasks.G6.LocalNormalForm.ChartGeometry
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Strict local energy comparison on chart cubes around the triangular bipyramid. -/

open scoped InnerProductSpace

set_option Elab.async false

@[expose] public section

namespace FivePointEnergy.Tasks.G6.LocalNormalForm

open FivePointEnergy.TaskStatements.G6

private theorem sqrt3_div_three_sq : (Real.sqrt 3 / 3)^2 = (1 : ℝ) / 3 := by
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private theorem tbp_axis_left : (tbp 0 : E3) = SphericalGeometry.vec3 1 0 0 := by
  change (avatar tbpAvatar ((0 : Fin 4).castSucc) : E3) = _
  rw [avatar_castSucc, inverseStereo_val]
  norm_num [tbpAvatar, plane_norm_sq]

private theorem tbp_axis_right : (tbp 2 : E3) = SphericalGeometry.vec3 (-1) 0 0 := by
  change (avatar tbpAvatar ((2 : Fin 4).castSucc) : E3) = _
  rw [avatar_castSucc, inverseStereo_val]
  norm_num [tbpAvatar, plane_norm_sq]

private theorem tbp_ring_left : (tbp 1 : E3) = SphericalGeometry.vec3 0 (-Real.sqrt 3 / 2) (-1 / 2) := by
  change (avatar tbpAvatar ((1 : Fin 4).castSucc) : E3) = _
  rw [avatar_castSucc, inverseStereo_val]
  simp only [tbpAvatar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    plane_norm_sq, plane_zero, plane_one, neg_sq, sqrt3_div_three_sq]
  norm_num
  congr 1 <;> ring

private theorem tbp_ring_right : (tbp 3 : E3) = SphericalGeometry.vec3 0 (Real.sqrt 3 / 2) (-1 / 2) := by
  change (avatar tbpAvatar ((3 : Fin 4).castSucc) : E3) = _
  rw [avatar_castSucc, inverseStereo_val]
  simp only [tbpAvatar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, plane_norm_sq, plane_zero, plane_one, sqrt3_div_three_sq]
  norm_num
  congr 1 <;> ring_nf <;> rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] <;> norm_num <;> ring

private theorem tbp_ring_north : (tbp 4 : E3) = (northPole : E3) := by
  change (avatar tbpAvatar (Fin.last 4) : E3) = _
  rw [avatar_last]

/-- The reference chart center has the exact axial and equilateral ring data. -/
theorem tbp_reference :
    EquilateralReference (tbp 0 : E3) (tbp 1 : E3) (tbp 3 : E3) (northPole : E3) := by
  rw [← tbp_ring_north]
  refine ⟨SphericalGeometry.sphere_norm _,
    ⟨SphericalGeometry.sphere_norm _,SphericalGeometry.sphere_norm _,SphericalGeometry.sphere_norm _⟩,
    ?_,?_,?_,?_⟩
  · rw [tbp_axis_left, tbp_ring_left, tbp_ring_right, tbp_ring_north, northPole_val]
    norm_num [PiLp.inner_apply, Fin.sum_univ_succ, RCLike.inner_apply]
  · norm_num [base_eq_chord, tbp_chord_table, tbpChords]
  · rw [tbp_ring_left,tbp_ring_right,tbp_ring_north,northPole_val]
    ext i
    fin_cases i <;> norm_num [PiLp.add_apply] <;> ring
  · intro v
    unfold dotSquareSum
    rw [tbp_axis_left,tbp_ring_left,tbp_ring_right,tbp_ring_north,northPole_val,
      SphericalGeometry.norm_sq_coordinates]
    norm_num [PiLp.inner_apply, Fin.sum_univ_succ, RCLike.inner_apply]
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring

/-- The wider box uses the same centre as `Ω₀`. -/
noncomputable def analyticCube (p : PotentialId) : Set Coordinates :=
  { q | ∀ i, |q i - tbpCenter i| ≤ (analyticRadius p : ℝ) }

private theorem chart_coord_close {q : Coordinates} {h : ℝ}
    (hh : 0 ≤ h) (hq : ∀ i, |q i - tbpCenter i| ≤ h) (i : Fin 4) (d : Fin 2) :
    |fromCoordinates q i d - tbpAvatar i d| ≤ h := by
  fin_cases i <;> fin_cases d <;> simp [fromCoordinates,tbpAvatar,plane_zero,plane_one]
  · have h0 := hq 0
    change |q 0 - 1| ≤ h at h0
    exact h0
  · exact hh
  · have h1 := hq 1
    change |q 1 - 0| ≤ h at h1
    simpa using h1
  · have h2 := hq 2
    change |q 2 - (-(Real.sqrt 3 / 3))| ≤ h at h2
    simpa only [sub_neg_eq_add] using h2
  · have h3 := hq 3
    change |q 3 - (-1)| ≤ h at h3
    simpa only [sub_neg_eq_add] using h3
  · have h4 := hq 4
    change |q 4 - 0| ≤ h at h4
    simpa using h4
  · have h5 := hq 5
    change |q 5 - 0| ≤ h at h5
    simpa using h5
  · have h6 := hq 6
    change |q 6 - Real.sqrt 3 / 3| ≤ h at h6
    exact h6

private theorem chart_sq_dist {p q : Plane} {h : ℝ}
    (hx : |p 0 - q 0| ≤ h) (hy : |p 1 - q 1| ≤ h) : dist p q ^ 2 ≤ 2 * h^2 := by
  rw [dist_eq_norm,plane_sub_norm_sq]
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hy 2
  simp only [sq_abs] at h₁ h₂
  linarith only [h₁,h₂]


private theorem abs_le_dist_add (a b : ℝ) : |b| ≤ |a - b| + |a| := by
  simpa only [sub_add_cancel, abs_sub_comm b a] using abs_add_le (b - a) a

private theorem chart_den_axis {p q : Plane} {h : ℝ} (hh : h ≤ 1 / 16) (hq : |q 0| = 1)
    (hx : |p 0 - q 0| ≤ h) : 481 / 256 ≤ 1 + ‖p‖ ^ 2 := by
  have he := abs_le_dist_add (p 0) (q 0)
  rw [hq] at he
  have hpx : (15 / 16 : ℝ) ≤ |p 0| := by linarith only [he,hx,hh]
  have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 15 / 16) hpx 2
  rw [sq_abs] at hs
  rw [plane_norm_sq]
  nlinarith only [hs,sq_nonneg (p 1)]

private theorem chart_den_ring {p q : Plane} {h : ℝ} (hh : h ≤ 1 / 16) (hq : (q 1)^2 = 1 / 3)
    (hy : |p 1 - q 1| ≤ h) : 5 / 4 ≤ 1 + ‖p‖ ^ 2 := by
  have hv : (9 / 16 : ℝ) ≤ |q 1| := by
    apply (sq_le_sq₀ (by norm_num) (abs_nonneg _)).mp
    rw [sq_abs,hq]
    norm_num
  have hpy : (1 / 2 : ℝ) ≤ |p 1| := by linarith only [abs_le_dist_add (p 1) (q 1),hv,hy,hh]
  have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hpy 2
  rw [sq_abs] at hs
  rw [plane_norm_sq]
  nlinarith only [hs,sq_nonneg (p 0)]

private theorem chart_axis0_dist {q : Coordinates} {h : ℝ} (h₀ : 0 ≤ h) (h₁ : h ≤ 1 / 16)
    (hq : ∀ i, |q i - tbpCenter i| ≤ h) :
    ‖(avatar (fromCoordinates q) 0 : E3) - (tbp 0 : E3)‖ ≤ 21 / 20 * h := by
  let a := fromCoordinates q 0
  let b := tbpAvatar 0
  have ha : 481 / 256 ≤ 1 + ‖a‖ ^ 2 :=
    chart_den_axis h₁ (by norm_num [b,tbpAvatar]) (chart_coord_close h₀ hq 0 0)
  have hb : 2 ≤ 1 + ‖b‖ ^ 2 := by norm_num [b,tbpAvatar,plane_norm_sq]
  have hd : dist a b ^ 2 ≤ h ^ 2 := by
    rw [dist_eq_norm,plane_sub_norm_sq]
    have hs := pow_le_pow_left₀ (abs_nonneg _) (chart_coord_close h₀ hq 0 0) 2
    simp only [sq_abs] at hs
    simpa [a,b,fromCoordinates,tbpAvatar,plane_zero,plane_one] using hs
  change ‖(avatar (fromCoordinates q) ((0 : Fin 4).castSucc) : E3) -
    (avatar tbpAvatar ((0 : Fin 4).castSucc) : E3)‖ ≤ _
  simp only [avatar_castSucc]
  exact stereo_dist_le a b (by norm_num) ha hb hd (by positivity) (by
    norm_num; nlinarith only [sq_nonneg h])

private theorem chart_axis2_dist {q : Coordinates} {h : ℝ} (h₀ : 0 ≤ h) (h₁ : h ≤ 1 / 16)
    (hq : ∀ i, |q i - tbpCenter i| ≤ h) :
    ‖(avatar (fromCoordinates q) 2 : E3) + (tbp 0 : E3)‖ ≤ 3 / 2 * h := by
  have hanti : (tbp 2 : E3) = -(tbp 0 : E3) := by
    rw [tbp_axis_right,tbp_axis_left]
    ext i
    fin_cases i <;> norm_num [PiLp.neg_apply]
  rw [← sub_neg_eq_add, ← hanti]
  let a := fromCoordinates q 2
  let b := tbpAvatar 2
  have ha : 481 / 256 ≤ 1 + ‖a‖ ^ 2 :=
    chart_den_axis h₁ (by norm_num [b,tbpAvatar]) (chart_coord_close h₀ hq 2 0)
  have hb : 2 ≤ 1 + ‖b‖ ^ 2 := by norm_num [b,tbpAvatar,plane_norm_sq]
  have hd := chart_sq_dist (chart_coord_close h₀ hq 2 0) (chart_coord_close h₀ hq 2 1)
  change ‖(avatar (fromCoordinates q) ((2 : Fin 4).castSucc) : E3) -
    (avatar tbpAvatar ((2 : Fin 4).castSucc) : E3)‖ ≤ _
  simp only [avatar_castSucc]
  exact stereo_dist_le a b (by norm_num) ha hb hd (by positivity) (by
    norm_num; nlinarith only [sq_nonneg h])

private theorem chart_ring_dist {q : Coordinates} {h : ℝ} (h₀ : 0 ≤ h) (h₁ : h ≤ 1 / 16)
    (hq : ∀ i, |q i - tbpCenter i| ≤ h) (i : Fin 4)
    (hi : i = 1 ∨ i = 3) :
    ‖(avatar (fromCoordinates q) i.castSucc : E3) - (tbp i.castSucc : E3)‖ ≤ 11 / 5 * h := by
  let a := fromCoordinates q i
  let b := tbpAvatar i
  have hby : (b 1)^2 = 1 / 3 := by
    rcases hi with rfl | rfl <;> norm_num [b,tbpAvatar,neg_sq,sqrt3_div_three_sq]
  have ha : 5 / 4 ≤ 1 + ‖a‖ ^ 2 := chart_den_ring h₁ hby (chart_coord_close h₀ hq i 1)
  have hb : 4 / 3 ≤ 1 + ‖b‖ ^ 2 := by rw [plane_norm_sq,hby]; nlinarith only [sq_nonneg (b 0)]
  have hd := chart_sq_dist (chart_coord_close h₀ hq i 0) (chart_coord_close h₀ hq i 1)
  change ‖(avatar (fromCoordinates q) i.castSucc : E3) - (avatar tbpAvatar i.castSucc : E3)‖ ≤ _
  simp only [avatar_castSucc]
  exact stereo_dist_le a b (by norm_num) ha hb hd (by positivity) (by
    norm_num; nlinarith only [sq_nonneg h])


private theorem inner_north (v : E3) : ⟪(northPole : E3), v⟫_ℝ = v 2 := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ,RCLike.inner_apply]

private theorem inner_axis (v : E3) : ⟪(tbp 0 : E3), v⟫_ℝ = v 0 := by
  rw [tbp_axis_left]
  simp [PiLp.inner_apply,Fin.sum_univ_succ,RCLike.inner_apply]

private theorem chart_signs {q : Coordinates} {h : ℝ} (hh : h ≤ 1 / 16)
    (hq : ∀ i, |q i - tbpCenter i| ≤ h) : 0 < q 0 ∧ q 2 < 0 ∧ 0 < q 6 := by
  have h0 := (abs_le.mp (hq 0)).1
  have h2 := (abs_le.mp (hq 2)).2
  have h6 := (abs_le.mp (hq 6)).1
  have hs : (1 : ℝ) / 2 ≤ Real.sqrt 3 / 3 := by
    apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
    rw [sqrt3_div_three_sq]
    norm_num
  norm_num [tbpCenter] at h0 h2 h6
  exact ⟨by linarith only [h0,hh],by linarith only [h2,hs,hh],by linarith only [h6,hs,hh]⟩

private theorem fromCoordinates_inj : Function.Injective fromCoordinates := by
  intro q r h
  ext i
  fin_cases i
  · simpa [fromCoordinates] using congrArg (fun x : Parameters => x 0 0) h
  · simpa [fromCoordinates] using congrArg (fun x : Parameters => x 1 0) h
  · simpa [fromCoordinates] using congrArg (fun x : Parameters => x 1 1) h
  · simpa [fromCoordinates] using congrArg (fun x : Parameters => x 2 0) h
  · simpa [fromCoordinates] using congrArg (fun x : Parameters => x 2 1) h
  · simpa [fromCoordinates] using congrArg (fun x : Parameters => x 3 0) h
  · simpa [fromCoordinates] using congrArg (fun x : Parameters => x 3 1) h

set_option maxHeartbeats 500000 in
/-- In the centered chart the three zero shape variables force the reference chart point. -/
theorem eq_center_of_zero_shape {q : Coordinates}
    (hSigns : 0 < q 0 ∧ q 2 < 0 ∧ 0 < q 6)
    {s : PoleAxis (avatar (fromCoordinates q) 0 : E3) (avatar (fromCoordinates q) 2 : E3)}
    {w : E3} {d : ℝ} (hcent : (avatar (fromCoordinates q) 1 : E3) +
      (avatar (fromCoordinates q) 3 : E3) + (northPole : E3) = w + d • s.direction)
    (hv : ‖s.midpoint‖ = 0) (hw : ‖w‖ = 0)
    (hJ : dotSquareSum (avatar (fromCoordinates q) 1 : E3) (avatar (fromCoordinates q) 3 : E3)
      (northPole : E3) s.direction = 0) : q = tbpCenter := by
  let X := avatar (fromCoordinates q)
  let a : E3 := X 0
  let b : E3 := X 2
  let x : E3 := X 1
  let y : E3 := X 3
  let z : E3 := northPole
  let e := s.direction
  have ha : ‖a‖ = 1 := SphericalGeometry.sphere_norm _
  have hx : ‖x‖ = 1 := SphericalGeometry.sphere_norm _
  have hy : ‖y‖ = 1 := SphericalGeometry.sphere_norm _
  have hz : ‖z‖ = 1 := SphericalGeometry.sphere_norm _
  have hv0 := norm_eq_zero.mp hv
  have hw0 := norm_eq_zero.mp hw
  have hr : s.halfLength = 1 := by
    apply (sq_eq_sq₀ s.halfLength_pos.le zero_le_one).mp
    simpa [hv] using s.norm_eq
  have hae : a = e := by simpa [a,X,e,hv0,hr] using s.left_eq
  have hbe : b = -e := by simpa [b,X,e,hv0,hr] using s.right_eq
  change ⟪x, e⟫_ℝ ^ 2 + ⟪y, e⟫_ℝ ^ 2 + ⟪z, e⟫_ℝ ^ 2 = 0 at hJ
  have hxe : ⟪x, e⟫_ℝ = 0 := by nlinarith only [hJ,sq_nonneg ⟪y,e⟫_ℝ,sq_nonneg ⟪z,e⟫_ℝ]
  have hye : ⟪y, e⟫_ℝ = 0 := by nlinarith only [hJ,sq_nonneg ⟪x,e⟫_ℝ,sq_nonneg ⟪z,e⟫_ℝ]
  have hze : ⟪z, e⟫_ℝ = 0 := by nlinarith only [hJ,sq_nonneg ⟪x,e⟫_ℝ,sq_nonneg ⟪y,e⟫_ℝ]
  have hd : d = 0 := by
    have ax := axialCentroid_sq_le s.direction_unit (show ⟪w,e⟫_ℝ = 0 by simp [hw0]) hcent
    change d ^ 2 ≤ 3 * (⟪x,e⟫_ℝ ^ 2 + ⟪y,e⟫_ℝ ^ 2 + ⟪z,e⟫_ℝ ^ 2) at ax
    rw [hJ] at ax
    nlinarith only [ax]
  have hQ : x + y + z = 0 := by simpa [x,y,z,X,hw0,hd] using hcent
  have ha₁ : a 1 = 0 := by
    change (avatar (fromCoordinates q) ((0 : Fin 4).castSucc) : E3) 1 = 0
    rw [avatar_castSucc,inverseStereo_coord_one]
    simp [fromCoordinates]
  have ha₂ : a 2 = 0 := by
    rw [hae]
    simpa only [z,inner_north] using hze
  obtain ⟨hqx,hqyNeg,hqyPos⟩ := hSigns
  have ha₀pos : 0 < a 0 := by
    change 0 < (avatar (fromCoordinates q) ((0 : Fin 4).castSucc) : E3) 0
    rw [avatar_castSucc,inverseStereo_coord_zero]
    simp only [fromCoordinates,Matrix.cons_val_zero,plane_zero]
    positivity
  have ha₀ : a 0 = 1 := by
    have ha' := SphericalGeometry.norm_sq_coordinates a
    rw [ha,ha₁,ha₂] at ha'
    apply (sq_eq_sq₀ ha₀pos.le zero_le_one).mp
    nlinarith only [ha']
  have ha' : a = (tbp 0 : E3) := by
    rw [tbp_axis_left]
    ext i
    fin_cases i <;> simp [ha₀,ha₁,ha₂]
  have hb' : b = (tbp 2 : E3) := by
    rw [hbe,← hae,ha',tbp_axis_left,tbp_axis_right]
    ext i
    fin_cases i <;> norm_num [PiLp.neg_apply]
  have heq := hae.symm.trans ha'
  have hx₀ : x 0 = 0 := by
    rw [← inner_axis,← heq,real_inner_comm x e]
    exact hxe
  have hy₀ : y 0 = 0 := by
    rw [← inner_axis,← heq,real_inner_comm y e]
    exact hye
  have hz_eq (u v : E3) (hu : ‖u‖ = 1) (hvv : ‖v‖ = 1) (hsum : u + v + z = 0) : u 2 = -1 / 2 := by
    have e₀ : u + z = -v := by
      calc u + z = (u + v + z) - v := by abel
        _ = _ := by rw [hsum,zero_sub]
    have hnorm := norm_add_sq_real u z
    rw [e₀,norm_neg,hu,hvv,hz,show ⟪u,z⟫_ℝ = u 2 by rw [← real_inner_comm u z]; exact inner_north u] at hnorm
    linarith only [hnorm]
  have hx₂ := hz_eq x y hx hy hQ
  have hy₂ := hz_eq y x hy hx (by simpa [add_comm y x] using hQ)
  have hx₁neg : x 1 < 0 := by
    change (avatar (fromCoordinates q) ((1 : Fin 4).castSucc) : E3) 1 < 0
    rw [avatar_castSucc,inverseStereo_coord_one]
    change 2 * q 2 / (1 + ‖plane (q 1) (q 2)‖ ^ 2) < 0
    exact div_neg_of_neg_of_pos (by linarith only [hqyNeg]) (by positivity)
  have hy₁pos : 0 < y 1 := by
    change 0 < (avatar (fromCoordinates q) ((3 : Fin 4).castSucc) : E3) 1
    rw [avatar_castSucc,inverseStereo_coord_one]
    change 0 < 2 * q 6 / (1 + ‖plane (q 5) (q 6)‖ ^ 2)
    positivity
  have hx₁ : x 1 = -Real.sqrt 3 / 2 := by
    have hs := SphericalGeometry.norm_sq_coordinates x
    rw [hx,hx₀,hx₂] at hs
    have hsq : (-(x 1)) ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
      nlinarith only [hs,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have ee := (sq_eq_sq₀ (neg_nonneg.mpr hx₁neg.le) (by positivity)).mp hsq
    linarith only [ee]
  have hy₁ : y 1 = Real.sqrt 3 / 2 := by
    have hs := SphericalGeometry.norm_sq_coordinates y
    rw [hy,hy₀,hy₂] at hs
    apply (sq_eq_sq₀ hy₁pos.le (by positivity)).mp
    nlinarith only [hs,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hx' : x = (tbp 1 : E3) := by
    rw [tbp_ring_left]
    ext i
    fin_cases i <;> simp [hx₀,hx₁,hx₂]
  have hy' : y = (tbp 3 : E3) := by
    rw [tbp_ring_right]
    ext i
    fin_cases i <;> simp [hy₀,hy₁,hy₂]
  have hvtx (i : Fin 4) : (X i.castSucc : E3) = (tbp i.castSucc : E3) := by
    fin_cases i
    · exact ha'
    · exact hx'
    · exact hb'
    · exact hy'
  apply fromCoordinates_inj
  change fromCoordinates q = tbpAvatar
  funext i
  apply inverseStereo_injective
  apply Subtype.ext
  simpa only [X,tbp,avatar_castSucc] using hvtx i

/-- Strict local comparison on the larger, potential-dependent chart cube. -/
theorem analyticCube_lt (p : PotentialId) {q : Coordinates}
    (hq : q ∈ analyticCube p) (hne : q ≠ tbpCenter) :
    energy p.potential tbp < energy p.potential (avatar (fromCoordinates q)) := by
  let X := avatar (fromCoordinates q)
  let a : E3 := X 0
  let b : E3 := X 2
  let x : E3 := X 1
  let y : E3 := X 3
  let z : E3 := northPole
  let e₀ : E3 := tbp 0
  let h : ℝ := analyticRadius p
  have h₀ : 0 ≤ h := (analyticRadius_pos p).le
  have h₁ : h ≤ 1 / 16 := analyticRadius_le p
  have ha : ‖a‖ = 1 := SphericalGeometry.sphere_norm _
  have hb : ‖b‖ = 1 := SphericalGeometry.sphere_norm _
  have hx : ‖x‖ = 1 := SphericalGeometry.sphere_norm _
  have hy : ‖y‖ = 1 := SphericalGeometry.sphere_norm _
  have haNear : ‖a - e₀‖ ≤ 21 / 20 * h := chart_axis0_dist h₀ h₁ hq
  have hbNear : ‖b + e₀‖ ≤ 3 / 2 * h := chart_axis2_dist h₀ h₁ hq
  have hxNear : ‖x - (tbp 1 : E3)‖ ≤ 11 / 5 * h := chart_ring_dist h₀ h₁ hq 1 (.inl rfl)
  have hyNear : ‖y - (tbp 3 : E3)‖ ≤ 11 / 5 * h := chart_ring_dist h₀ h₁ hq 3 (.inr rfl)
  have hab : a ≠ b := by
    intro heq
    have he := SphericalGeometry.sphere_norm (tbp 0)
    have comb : (e₀ - a) + (b + e₀) = (2 : ℝ) • e₀ := by rw [heq]; module
    have htri := norm_add_le (e₀ - a) (b + e₀)
    rw [comb,norm_smul,norm_sub_rev,he] at htri
    norm_num at htri
    linarith only [htri,haNear,hbNear,h₁]
  let s := PoleAxis.ofUnit ha hb hab
  let d := ⟪x + y + z, s.direction⟫_ℝ
  let w := x + y + z - d • s.direction
  have hshape : ‖s.midpoint‖ ≠ 0 ∨ ‖w‖ ≠ 0 ∨ dotSquareSum x y z s.direction ≠ 0 := by
    by_contra! hf
    exact hne (eq_center_of_zero_shape (chart_signs h₁ hq) (centroid_decomposition (x + y + z) s.direction
      s.direction_unit).1 hf.1 hf.2.1 hf.2.2)
  have hlt := groupedEnergy_gt_of_dist p ha hb hab hx hy tbp_reference haNear hbNear hxNear hyNear hshape
  have hlast : (X 4 : E3) = z := rfl
  rw [energy_eq_groupedEnergy p X, hlast]
  exact hlt

end FivePointEnergy.Tasks.G6.LocalNormalForm
