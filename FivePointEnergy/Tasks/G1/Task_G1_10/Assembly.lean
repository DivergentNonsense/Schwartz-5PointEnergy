module

public import FivePointEnergy.Tasks.G1.Task_G1_5
public import FivePointEnergy.Tasks.G1.Task_G1_6
import Mathlib.Tactic.Linarith

/-! Conditional assembly of Tumanov's global minimum from the main special case.
The G1-5 and G1-6 reductions are actual imported proofs. The remaining inputs
are G1-8 and the minimizing configurations in its equatorial representation.
The final conclusion quantifies over all labelled tuples, including collisions.
-/

@[expose] public section

noncomputable section

namespace FivePointEnergy.Tasks.G1.Task_G1_10.Assembly

open FivePointEnergy.Contracts FivePointEnergy.TaskStatements.G1

/-- Orthogonal congruence preserves Tumanov's inner-product energy. -/
theorem innerEnergy_congruent {n : ℕ} {X Y : Config n} (h : Congruent X Y) :
    tumanovEnergy X = tumanovEnergy Y := by
  have he := energy_congruent (G 2) h
  rw [energy_G2_eq_tumanovEnergy, energy_G2_eq_tumanovEnergy] at he
  linarith

private theorem congruent_trans {n : ℕ} {X Y Z : Config n}
    (hXY : Congruent X Y) (hYZ : Congruent Y Z) : Congruent X Z := by
  obtain ⟨Q, sigma, hQ⟩ := hXY
  obtain ⟨R, tau, hR⟩ := hYZ
  refine ⟨Q.trans R, sigma.trans tau, ?_⟩
  intro i
  change R (Q (X i : E3)) = (Z (tau (sigma i)) : E3)
  rw [hQ, hR]

/-- G1-5 and G1-6 reduce every minimum to the equatorial classification input. -/
theorem minimizer_congruent (h8 : G1_8)
    (hSpecial : ∀ X : Config 5, TumanovMinimizer X → EquatorRepresentation X →
      Congruent X tbp) (X : Config 5) (hX : TumanovMinimizer X) : Congruent X tbp := by
  obtain ⟨_, _, _, Y, hXY, hYvalid, hYplane, hYstationary, lam, hD⟩ :=
    Task_G1_5.proof X hX
  have hzero : ∃ k : Fin 3, centroidCoordinate Y k = 0 := by
    by_contra! h
    exact Task_G1_6.proof Y lam hYvalid hD h
  have hY : TumanovMinimizer Y := by
    intro Z
    rw [← innerEnergy_congruent hXY]
    exact hX Z
  have hrep : EquatorRepresentation Y :=
    h8 Y lam hYvalid hYplane hYstationary hD hzero
  exact congruent_trans hXY (hSpecial Y hY hrep)

/-- Compact existence turns classification of minima into the all-tuples comparison and equality. -/
theorem of_minimizer_classification
    (hClass : ∀ X : Config 5, TumanovMinimizer X → Congruent X tbp) : G1_10 := by
  obtain ⟨Z, hZ⟩ := exists_tumanov_minimizer
  have hZT : Congruent Z tbp := hClass Z hZ
  have hT : TumanovMinimizer tbp := by
    intro Y
    rw [← innerEnergy_congruent hZT]
    exact hZ Y
  intro X
  constructor
  · have h := hT X
    rw [energy_G2_eq_tumanovEnergy, energy_G2_eq_tumanovEnergy]
    linarith
  · constructor
    · intro he
      have hEq : tumanovEnergy X = tumanovEnergy tbp := by
        rw [energy_G2_eq_tumanovEnergy, energy_G2_eq_tumanovEnergy] at he
        linarith
      apply hClass X
      intro Y
      rw [hEq]
      exact hT Y
    · intro hcong
      exact (energy_congruent (G 2) hcong).symm

/-- The two explicit classification inputs give the unchanged public G1-10 conclusion. -/
theorem assemble (h8 : G1_8)
    (hSpecial : ∀ X : Config 5, TumanovMinimizer X → EquatorRepresentation X →
      Congruent X tbp) : G1_10 :=
  of_minimizer_classification (minimizer_congruent h8 hSpecial)

end FivePointEnergy.Tasks.G1.Task_G1_10.Assembly
