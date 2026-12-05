import FivePointEnergy.Tasks.G1.Task_G1_10.Diagonal
import FivePointEnergy.Tasks.G1.Task_G1_10.Roots
import FivePointEnergy.Tasks.G1.Task_G1_10.Assembly
import Verification.AxiomAudit

/-! Independent exact-type and axiom checks for the G1-10 partial delivery. -/

open FivePointEnergy FivePointEnergy.Contracts
open FivePointEnergy.TaskStatements.G1
open FivePointEnergy.Tasks.G1.Task_G1_10
open scoped ComplexConjugate

example : ∀ r x : ℝ, r^2 * Diagonal.f r x =
    (-r*x+r+2)*Diagonal.g r x + Diagonal.a r*x + Diagonal.b r := Diagonal.linear_identity

example : ∀ r : ℝ, r*(Diagonal.b r)^2 - (2-2*r)*Diagonal.a r*Diagonal.b r +
    (8*r^3+3*r)*(Diagonal.a r)^2 =
    2*r^3*(2*r+1)*(2*r^2+2*r+1)*(6*r^2-9*r+8)*Diagonal.cubic r :=
  Diagonal.resultant_identity

example : ∀ r x : ℝ, r ≠ 0 → Diagonal.f r x = 0 → Diagonal.g r x = 0 →
    (2*r+1)*Diagonal.cubic r = 0 := Diagonal.parameter_factor

example : ∀ r : ℝ, Diagonal.cubic r = 0 →
    -(287 : ℝ)/1000 < r ∧ r < -(285 : ℝ)/1000 := Diagonal.cubic_bounds

example : ∀ r x : ℝ, Diagonal.g r x =
    (x-2*r-1)*(r*x+2-r+2*r^2)+2*Diagonal.cubic r := Diagonal.radial_identity

example : ∀ x : ℝ, Diagonal.f (-(1 : ℝ)/2) x = 0 → x = 1 := Diagonal.half_branch

example : ∀ r x : ℝ, Diagonal.cubic r = 0 → x ∈ Set.Icc (-3 : ℝ) 3 →
    Diagonal.g r x = 0 → x = 2*r+1 := Diagonal.cubic_branch

example : ∀ r x : ℝ, r ≠ 0 → x ∈ Set.Icc (-3 : ℝ) 3 →
    Diagonal.f r x = 0 → Diagonal.g r x = 0 →
    (r = -(1 : ℝ)/2 ∧ x = 1) ∨ (Diagonal.cubic r = 0 ∧ x = 2*r+1) := Diagonal.classify

example : ∀ x : ℝ, Diagonal.g 0 x = 0 → x = 0 := Diagonal.zero_branch

example : ∀ r : ℝ, Diagonal.cubic r = 0 →
    (27 : ℝ)/4 < Diagonal.pyramidEnergy r := Diagonal.cubic_energy_gt

example : ∀ (r : ℝ), r ≠ 0 → ∀ x y : ℂ, y = conj x →
    eliminationF r x y = 0 → eliminationH r x y = 0 → eliminationH r y x = 0 →
    ∃ a : ℝ, x = (a : ℂ) ∧ y = (a : ℂ) := Roots.real_diagonal

example : ∀ (x : ℝ) (z : ℂ),
    Roots.polynomial x z = (z-1)*(z^2+(1-(x : ℂ))*z+1) := Roots.factor

example : ∀ z : ℂ, Roots.polynomial 1 z = 0 ↔
    z = 1 ∨ z = Complex.I ∨ z = -Complex.I := Roots.half_roots

example : ∀ (r : ℝ) (z : ℂ), ‖z‖ = 1 → z^2-2*(r : ℂ)*z+1 = 0 →
    z.re = r := Roots.quadratic_re

example : ∀ (r : ℝ) (z : ℂ), ‖z‖ = 1 → Roots.polynomial (2*r+1) z = 0 →
    z = 1 ∨ z.re = r := Roots.cubic_roots_re

example : ∀ {n : ℕ} {X Y : Config n}, Congruent X Y →
    tumanovEnergy X = tumanovEnergy Y := Assembly.innerEnergy_congruent

example : G1_8 → (∀ X : Config 5, TumanovMinimizer X → EquatorRepresentation X →
    Congruent X tbp) → ∀ X : Config 5, TumanovMinimizer X → Congruent X tbp :=
  Assembly.minimizer_congruent

example : (∀ X : Config 5, TumanovMinimizer X → Congruent X tbp) → G1_10 :=
  Assembly.of_minimizer_classification

example : G1_8 → (∀ X : Config 5, TumanovMinimizer X → EquatorRepresentation X →
    Congruent X tbp) → Contracts.TumanovMinimum := Assembly.assemble

-- The actual public conclusion quantifies over every labelled tuple.
example (h8 : G1_8)
    (hs : ∀ X : Config 5, TumanovMinimizer X → EquatorRepresentation X → Congruent X tbp) :
    ∀ X : Config 5, energy (G 2) tbp ≤ energy (G 2) X ∧
      (energy (G 2) tbp = energy (G 2) X ↔ Congruent X tbp) := Assembly.assemble h8 hs

-- Exact fixtures check the zero and half-parameter equations and complex roots.
example : Diagonal.f (-(1 : ℝ)/2) 1 = 0 ∧ Diagonal.g (-(1 : ℝ)/2) 1 = 0 := by
  norm_num [Diagonal.f, Diagonal.g]
example : Diagonal.f 0 0 = 0 ∧ Diagonal.g 0 0 = 0 := by norm_num [Diagonal.f, Diagonal.g]
example : Roots.polynomial 1 Complex.I = 0 := (Roots.half_roots _).mpr (.inr (.inl rfl))
example : Roots.polynomial 1 (-Complex.I) = 0 := (Roots.half_roots _).mpr (.inr (.inr rfl))
example {n : ℕ} (X : Config n) : energy (G 2) X = 4*tumanovEnergy X :=
  energy_G2_eq_tumanovEnergy X

#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_10.Diagonal.linear_identity
#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_10.Diagonal.resultant_identity
#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_10.Diagonal.parameter_factor
#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_10.Diagonal.cubic_bounds
#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_10.Diagonal.radial_identity
#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_10.Diagonal.half_branch
#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_10.Diagonal.cubic_branch
#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_10.Diagonal.classify
#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_10.Diagonal.zero_branch
#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_10.Diagonal.cubic_energy_gt
#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_10.Roots.real_diagonal
#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_10.Roots.factor
#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_10.Roots.half_roots
#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_10.Roots.quadratic_re
#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_10.Roots.cubic_roots_re
#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_10.Assembly.innerEnergy_congruent
#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_10.Assembly.minimizer_congruent
#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_10.Assembly.of_minimizer_classification
#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_10.Assembly.assemble

#print axioms FivePointEnergy.Tasks.G1.Task_G1_10.Assembly.assemble
