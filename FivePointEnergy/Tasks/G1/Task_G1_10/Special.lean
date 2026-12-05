module

public import FivePointEnergy.Tasks.G1.Task_G1_10.Geometry
import FivePointEnergy.Tasks.G1.Task_G1_5.Stationary

@[expose] public section
noncomputable section
namespace FivePointEnergy.Tasks.G1.Task_G1_10.Special
open FivePointEnergy.TaskStatements.G1 Coordinates Moments

/-- Composition of orthogonal transport and relabelling. -/
theorem congruent_trans {n : ℕ} {X Y Z : Config n}
    (hXY : Congruent X Y) (hYZ : Congruent Y Z) : Congruent X Z := by
  obtain ⟨Q,σ,hQ⟩ := hXY
  obtain ⟨R,τ,hR⟩ := hYZ
  refine ⟨Q.trans R,σ.trans τ,fun i => ?_⟩
  change R (Q (X i : E3))=(Z (τ (σ i)) : E3)
  rw [hQ,hR]

/-- Global minimality transfers through the verified energy-preserving congruence. -/
theorem minimizer_transfer {X Y : Config 5} (hXY : Congruent X Y)
    (hX : TumanovMinimizer X) : TumanovMinimizer Y := by
  intro Z
  rw [← Assembly.innerEnergy_congruent hXY]
  exact hX Z

/-- Product-one normalization leaves the bipyramid as the unique minimizing branch. -/
theorem normalized_minimizer (Y : Config 5) (r : ℝ) (z : Fin 3 → ℂ)
    (hr : r ∈ Set.Ioo (-1:ℝ) 1) (hr0 : r ≠ 0)
    (hz : ∀ i, ‖z i‖=1) (hi : Function.Injective z)
    (hY : ∀ i, (Y i : E3)=points r z i) (hM : TumanovMinimizer Y)
    (ht : product z=1) : Congruent Y tbp := by
  have hS := Task_G1_5.Stationary.of_minimizer hM
  rcases Elimination.normalized_branch Y r z hr hr0 hz hi hY hS ht with
    ⟨hr',ha⟩ | ⟨hc,ha⟩
  · apply Geometry.half_congruent Y z hi hz (by simpa only [hr'] using hY) ha ht
  · exact (Geometry.cubic_excluded Y r z hr hz hY hM ha ht hc).elim

def flipped (Y : Config 5) : Config 5 := fun i =>
  SphericalGeometry.sphereOrthogonal (LinearIsometryEquiv.neg ℝ)
    (Y (Equiv.swap 3 4 i))

/-- Central inversion and exchange of the reflected labels preserve congruence. -/
theorem flipped_congruent (Y : Config 5) : Congruent Y (flipped Y) := by
  refine ⟨LinearIsometryEquiv.neg ℝ,Equiv.swap 3 4,fun i => ?_⟩
  change -(Y i : E3)= -(Y (Equiv.swap 3 4 (Equiv.swap 3 4 i)) : E3)
  rw [Equiv.swap_apply_self]

/-- Central inversion changes all equatorial complex coordinates and r by one sign. -/
theorem flipped_coordinates (Y : Config 5) (r : ℝ) (z : Fin 3 → ℂ)
    (hY : ∀ i, (Y i : E3)=points r z i) :
    ∀ i, (flipped Y i : E3)=points (-r) (fun j => -z j) i := by
  intro i
  change -(Y (Equiv.swap 3 4 i) : E3)=_
  rw [hY]
  fin_cases i <;> ext k <;> fin_cases k <;> norm_num [points,Equiv.swap_apply_def]

/-- Every minimizing reflected representation is orthogonally congruent to the bipyramid. -/
theorem represented_minimizer (Y : Config 5) (r : ℝ) (z : Fin 3 → ℂ)
    (hr : r ∈ Set.Ioo (-1:ℝ) 1) (hz : ∀ i, ‖z i‖=1) (hi : Function.Injective z)
    (hY : ∀ i, (Y i : E3)=points r z i) (hM : TumanovMinimizer Y) : Congruent Y tbp := by
  by_cases hr0 : r=0
  · subst r
    exact Geometry.zero_congruent Y z hz hY hM
  · obtain ⟨a,ha,_,_,ht | ht⟩ := Elimination.real_parameters Y r z hr hr0 hz hi hY
      (Task_G1_5.Stationary.of_minimizer hM)
    · exact normalized_minimizer Y r z hr hr0 hz hi hY hM ht
    · have hC := flipped_congruent Y
      have hM' := minimizer_transfer hC hM
      have hr' : -r ∈ Set.Ioo (-1:ℝ) 1 := ⟨by linarith [hr.2],by linarith [hr.1]⟩
      have ht' : product (fun j => -z j)=1 := by
        dsimp [product] at *
        linear_combination -ht
      have hz' : ∀ i, ‖-z i‖=1 := by intro i; simpa using hz i
      have hi' : Function.Injective (fun j => -z j) := by
        intro i j h
        exact hi (neg_injective h)
      exact congruent_trans hC (normalized_minimizer (flipped Y) (-r) (fun j => -z j)
        hr' (neg_ne_zero.mpr hr0) hz' hi' (flipped_coordinates Y r z hY) hM' ht')

/-- Classification of the exact public equatorial representation supplied by G1-8. -/
theorem classify (X : Config 5) (hM : TumanovMinimizer X)
    (hR : EquatorRepresentation X) : Congruent X tbp := by
  obtain ⟨Y,hXY,r,hr,z,hi,hz,he,h3,h4⟩ := hR
  have hY : ∀ i, (Y i : E3)=points r z i := by
    intro i
    fin_cases i
    · exact he 0
    · exact he 1
    · exact he 2
    · exact h3
    · exact h4
  exact congruent_trans hXY
    (represented_minimizer Y r z hr hz hi hY (minimizer_transfer hXY hM))

end FivePointEnergy.Tasks.G1.Task_G1_10.Special
