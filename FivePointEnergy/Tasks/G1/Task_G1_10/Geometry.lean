module

public import FivePointEnergy.Tasks.G1.Task_G1_10.Labels
public import FivePointEnergy.Tasks.G1.Task_G1_10.Elimination
public import FivePointEnergy.Tasks.G1.Task_G1_10.Assembly

@[expose] public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace FivePointEnergy.Tasks.G1.Task_G1_10.Geometry
open FivePointEnergy.TaskStatements.G1 Coordinates Moments

/-- A finite injective family taking values among three prescribed roots is a permutation. -/
theorem root_permutation (z w : Fin 3 → ℂ) (hz : Function.Injective z)
    (hr : ∀ i, ∃ j, z i=w j) : ∃ τ : Equiv.Perm (Fin 3), ∀ i, z (τ i)=w i := by
  choose f hf using hr
  have hi : Function.Injective f := by
    intro i j h
    apply hz
    rw [hf i,hf j,h]
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,rfl⟩)
  refine ⟨e.symm,fun i => ?_⟩
  have h := hf (e.symm i)
  simpa only [show f (e.symm i)=i from e.apply_symm_apply i] using h

/-- The antipodal-pair branch forces the three equatorial inner products to equal -1/2. -/
theorem zero_inner (Y : Config 5) (z : Fin 3 → ℂ)
    (hz : ∀ i, ‖z i‖=1) (hY : ∀ i, (Y i : E3)=points 0 z i)
    (hM : TumanovMinimizer Y) :
    (z 0).re*(z 1).re+(z 0).im*(z 1).im= -(1:ℝ)/2 ∧
    (z 0).re*(z 2).re+(z 0).im*(z 2).im= -(1:ℝ)/2 ∧
    (z 1).re*(z 2).re+(z 1).im*(z 2).im= -(1:ℝ)/2 := by
  let a := (z 0).re*(z 1).re+(z 0).im*(z 1).im
  let b := (z 0).re*(z 2).re+(z 0).im*(z 2).im
  let c := (z 1).re*(z 2).re+(z 1).im*(z 2).im
  have hu0 := unit_coordinates (hz 0)
  have hu1 := unit_coordinates (hz 1)
  have hu2 := unit_coordinates (hz 2)
  have hl : -(3:ℝ)/2 ≤ a+b+c := by
    dsimp [a,b,c]
    nlinarith [sq_nonneg ((z 0).re+(z 1).re+(z 2).re),
      sq_nonneg ((z 0).im+(z 1).im+(z 2).im)]
  have he : (1+a)^2+(1+b)^2+(1+c)^2 ≤ 3/4 := by
    have h := hM tbp
    rw [tumanovEnergy_tbp] at h
    norm_num [tumanovEnergy,Fin.sum_univ_five,hY,points,Task_G1_8.inner_coords] at h
    dsimp [a,b,c]
    linarith
  have hab : a= -(1:ℝ)/2 ∧ b= -(1:ℝ)/2 ∧ c= -(1:ℝ)/2 := by
    have ha : (a+1/2)^2=0 := by nlinarith [sq_nonneg (a+1/2),sq_nonneg (b+1/2),sq_nonneg (c+1/2)]
    have hb : (b+1/2)^2=0 := by nlinarith [sq_nonneg (a+1/2),sq_nonneg (b+1/2),sq_nonneg (c+1/2)]
    have hc : (c+1/2)^2=0 := by nlinarith [sq_nonneg (a+1/2),sq_nonneg (b+1/2),sq_nonneg (c+1/2)]
    exact ⟨by nlinarith [ha],by nlinarith [hb],by nlinarith [hc]⟩
  exact hab

/-- The zero parameter gives the bipyramid up to orthogonal transport and labels. -/
theorem zero_congruent (Y : Config 5) (z : Fin 3 → ℂ)
    (hz : ∀ i, ‖z i‖=1) (hY : ∀ i, (Y i : E3)=points 0 z i)
    (hM : TumanovMinimizer Y) : Congruent Y tbp := by
  obtain ⟨h01,h02,h12⟩ := zero_inner Y z hz hY hM
  let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective ![1,3,4,0,2] (by decide)
  apply Gram.congruent_of_gram Y tbp σ
  intro i j
  rw [Gram.tbp_inner]
  have h0 := unit_coordinates (hz 0)
  have h1 := unit_coordinates (hz 1)
  have h2 := unit_coordinates (hz 2)
  fin_cases i <;> fin_cases j <;>
    simp only [hY,Task_G1_8.inner_coords]
  all_goals norm_num [points,σ,tbpChords]
  all_goals nlinarith

/-- The ten pair contributions in the reflected representation. -/
theorem energy_formula (Y : Config 5) (r : ℝ) (z : Fin 3 → ℂ)
    (hr : r ∈ Set.Ioo (-1 : ℝ) 1) (hz : ∀ i, ‖z i‖=1)
    (hY : ∀ i, (Y i : E3)=points r z i) :
    tumanovEnergy Y=9+(sx z)^2+(sy z)^2+(xx z)^2-3*xx z+(xy z)^2+
      4*r*sx z+2*r^2*xx z+4*r^4 := by
  have hu0 := unit_coordinates (hz 0)
  have hu1 := unit_coordinates (hz 1)
  have hu2 := unit_coordinates (hz 2)
  have hh : Real.sqrt (1-r^2)*Real.sqrt (1-r^2)=1-r^2 := by
    rw [← sq,Real.sq_sqrt (by nlinarith [hr.1,hr.2])]
  norm_num [tumanovEnergy,Fin.sum_univ_five,hY,points,Task_G1_8.inner_coords]
  rw [hh]
  dsimp [sx,sy,xx,xy]
  linear_combination
    (((z 0).re^2+(z 0).im^2+(z 1).re^2+(z 1).im^2+(z 2).re^2+(z 2).im^2+1)/2-
      ((z 0).re^2+(z 1).re^2+(z 2).re^2))*(hu0+hu1+hu2)-
    ((z 0).re^2+(z 0).im^2+1)/2*hu0-
    ((z 1).re^2+(z 1).im^2+1)/2*hu1-
    ((z 2).re^2+(z 2).im^2+1)/2*hu2

/-- A normalized real first moment reduces the complete energy to two real parameters. -/
theorem energy_real (Y : Config 5) (r a : ℝ) (z : Fin 3 → ℂ)
    (hr : r ∈ Set.Ioo (-1 : ℝ) 1) (hz : ∀ i, ‖z i‖=1)
    (hY : ∀ i, (Y i : E3)=points r z i)
    (ha : first z=(a : ℂ)) (ht : product z=1) :
    tumanovEnergy Y=27/4+a^2+(a^2-2*a)^2/4+4*r*a+3*r^2+
      r^2*(a^2-2*a)+4*r^4 := by
  have hnx := newton z hz
  rw [ha,ht] at hnx
  norm_num at hnx
  have hs := second_coordinates z hz
  have hx : sx z=a := by have h := congrArg Complex.re ha; simpa [first,sx] using h
  have hy : sy z=0 := by have h := congrArg Complex.im ha; simpa [first,sy] using h
  have hU : xx z=(a^2-2*a+3)/2 := by
    have h := congrArg Complex.re (hs.symm.trans hnx)
    norm_num [pow_succ] at h
    linarith
  have hV : xy z=0 := by
    have h := congrArg Complex.im (hs.symm.trans hnx)
    norm_num [pow_succ] at h
    linarith
  rw [energy_formula Y r z hr hz hY,hx,hy,hU,hV]
  ring

/-- The product-one half-parameter roots recover the second labelling of the bipyramid. -/
theorem half_congruent (Y : Config 5) (z : Fin 3 → ℂ)
    (hi : Function.Injective z) (hz : ∀ i, ‖z i‖=1)
    (hY : ∀ i, (Y i : E3)=points (-(1:ℝ)/2) z i)
    (ha : first z=1) (ht : product z=1) : Congruent Y tbp := by
  let w : Fin 3 → ℂ := ![1,Complex.I,-Complex.I]
  have hroot (i : Fin 3) : Roots.polynomial 1 (z i)=0 := by
    have h := cubic_roots z hz i
    rw [ha,ht] at h
    norm_num [Roots.polynomial] at *
    linear_combination h
  obtain ⟨τ,hτ⟩ := root_permutation z w hi (fun i => by
    rcases (Roots.half_roots (z i)).mp (hroot i) with h | h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩)
  let ρ := Labels.extend τ
  have hc (i : Fin 5) : (Y (ρ i) : E3)=points (-(1:ℝ)/2) w i := by
    refine Fin.addCases (m := 3) (n := 2) (fun j => ?_) (fun j => ?_) i
    · change (Y (Labels.extend τ (Fin.castAdd 2 j)) : E3)=_
      rw [Labels.extend_first,hY,points_first,points_first,hτ]
    · fin_cases j <;> norm_num [ρ,Labels.extend_three,Labels.extend_four,hY,points]
  let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective ![1,0,2,3,4] (by decide)
  have hs4 : Real.sqrt 4=2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]
  have hG (i j : Fin 5) : ⟪(Y (ρ i) : E3),(Y (ρ j) : E3)⟫_ℝ=
      ⟪(tbp (σ i) : E3),(tbp (σ j) : E3)⟫_ℝ := by
    rw [hc,hc,Gram.tbp_inner,Task_G1_8.inner_coords]
    fin_cases i <;> fin_cases j <;> norm_num [points,w,σ,tbpChords,hs4] <;>
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  obtain ⟨Q,hQ⟩ := Gram.orthogonal_transport (fun i => (Y (ρ i) : E3))
    (fun i => (tbp (σ i) : E3)) hG
  refine ⟨Q,ρ.symm.trans σ,fun i => ?_⟩
  simpa only [Equiv.trans_apply,Equiv.apply_symm_apply] using hQ (ρ.symm i)

/-- The cubic candidate's exact energy contradicts global minimality. -/
theorem cubic_excluded (Y : Config 5) (r : ℝ) (z : Fin 3 → ℂ)
    (hr : r ∈ Set.Ioo (-1:ℝ) 1) (hz : ∀ i, ‖z i‖=1)
    (hY : ∀ i, (Y i : E3)=points r z i) (hM : TumanovMinimizer Y)
    (ha : first z=((2*r+1:ℝ):ℂ)) (ht : product z=1) (hroot : Diagonal.cubic r=0) : False := by
  have he := energy_real Y r (2*r+1) z hr hz hY ha ht
  have hp : tumanovEnergy Y=Diagonal.pyramidEnergy r := by
    rw [he]
    dsimp [Diagonal.pyramidEnergy]
    ring
  have hle := hM tbp
  rw [hp,tumanovEnergy_tbp] at hle
  exact (not_lt_of_ge hle) (Diagonal.cubic_energy_gt r hroot)

end FivePointEnergy.Tasks.G1.Task_G1_10.Geometry
