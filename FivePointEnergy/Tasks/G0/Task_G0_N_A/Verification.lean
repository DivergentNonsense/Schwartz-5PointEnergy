import FivePointEnergy.Tasks.G0.Task_G0_N_A.Assembly
import Verification.AxiomAudit

/-! Independent type, axiom, and exponent-sign checks for the G0-N-A assembly. -/

open FivePointEnergy FivePointEnergy.Contracts
open FivePointEnergy.TaskStatements.G0 FivePointEnergy.TaskStatements.G1
open FivePointEnergy.TaskStatements.G2 FivePointEnergy.TaskStatements.G6
open FivePointEnergy.Tasks.G0.Task_G0_N_A.Assembly

example : G0_N → G2_N → FullDomainComparison .g3 → G1_N →
    TumanovMinimum → AuxiliaryComparisons → G0_N_A := assemble

example : ∀ F : ℝ → ℝ, GlobalStrict F → ∀ X : Config 5,
    Minimizes F X ↔ Congruent X tbp := fun _ => minimizes_iff_of_globalStrict

example : ∀ F : ℝ → ℝ, GlobalStrict F → ∀ X : Config 5, Valid X →
    (energy F X = energy F tbp ↔ Congruent X tbp) :=
  fun _ => energy_eq_iff_of_globalStrict

example : G0_N → G2_N → FullDomainComparison .g3 →
    ∀ X : Config 5, Valid X → ¬ Congruent X tbp →
      energy (G 3) tbp < energy (G 3) X := cubic_globalStrict

example : G0_N → G2_N → FullDomainComparison .g3 →
    ∀ X : Config 5, Minimizes (G 3) X ↔ Congruent X tbp := cubic_minimizes_iff

example : GlobalStrict (G 3) → TumanovMinimum → AuxiliaryComparisons →
    ∀ k : ℕ, 2 ≤ k → k ≤ 6 → ∀ X : Config 5,
      Minimizes (G k) X ↔ Congruent X tbp := auxiliary_minimizes_iff

example : GlobalStrict (G 3) → GlobalStrict (G 5) → G1_N →
    ∀ s ∈ Set.Ioo (-2 : ℝ) 0, ∀ X : Config 5, Valid X → ¬ Congruent X tbp →
      energy (riesz s) tbp < energy (riesz s) X := negative_globalStrict

example : GlobalStrict (G 3) → GlobalStrict (G 5) → G1_N →
    ∀ s ∈ Set.Ioo (-2 : ℝ) 0, ∀ X : Config 5,
      Minimizes (riesz s) X ↔ Congruent X tbp := negative_minimizes_iff

-- At s = -1 the potential is minus the chord length in the squared-chord variable.
example (u : ℝ) : riesz (-1) u = -(u ^ (1 / 2 : ℝ)) := by norm_num [riesz]

example (h3 : GlobalStrict (G 3)) (h5 : GlobalStrict (G 5)) (hI : G1_N) :
    ∀ X : Config 5, Minimizes (riesz (-1)) X ↔ Congruent X tbp :=
  negative_minimizes_iff h3 h5 hI (-1) (by norm_num)

-- The five integer exponents specialize the auxiliary field of the public task.
example (h : G0_N_A) (X : Config 5) :
    Minimizes (G 2) X ↔ Congruent X tbp := h.auxiliary 2 (by norm_num) (by norm_num) X
example (h : G0_N_A) (X : Config 5) :
    Minimizes (G 3) X ↔ Congruent X tbp := h.auxiliary 3 (by norm_num) (by norm_num) X
example (h : G0_N_A) (X : Config 5) :
    Minimizes (G 4) X ↔ Congruent X tbp := h.auxiliary 4 (by norm_num) (by norm_num) X
example (h : G0_N_A) (X : Config 5) :
    Minimizes (G 5) X ↔ Congruent X tbp := h.auxiliary 5 (by norm_num) (by norm_num) X
example (h : G0_N_A) (X : Config 5) :
    Minimizes (G 6) X ↔ Congruent X tbp := h.auxiliary 6 (by norm_num) (by norm_num) X

#audit_axioms FivePointEnergy.Tasks.G0.Task_G0_N_A.Assembly.minimizes_iff_of_globalStrict
#audit_axioms FivePointEnergy.Tasks.G0.Task_G0_N_A.Assembly.energy_eq_iff_of_globalStrict
#audit_axioms FivePointEnergy.Tasks.G0.Task_G0_N_A.Assembly.cubic_globalStrict
#audit_axioms FivePointEnergy.Tasks.G0.Task_G0_N_A.Assembly.cubic_minimizes_iff
#audit_axioms FivePointEnergy.Tasks.G0.Task_G0_N_A.Assembly.auxiliary_minimizes_iff
#audit_axioms FivePointEnergy.Tasks.G0.Task_G0_N_A.Assembly.negative_globalStrict
#audit_axioms FivePointEnergy.Tasks.G0.Task_G0_N_A.Assembly.negative_minimizes_iff
#audit_axioms FivePointEnergy.Tasks.G0.Task_G0_N_A.Assembly.assemble

#print axioms FivePointEnergy.Tasks.G0.Task_G0_N_A.Assembly.assemble
