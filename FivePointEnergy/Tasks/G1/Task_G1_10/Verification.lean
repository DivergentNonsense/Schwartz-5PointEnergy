import FivePointEnergy.Tasks.G1.Task_G1_10
import FivePointEnergy.Tasks.G1.Task_G1_10.Diagonal
import FivePointEnergy.Tasks.G1.Task_G1_10.Roots
import FivePointEnergy.Tasks.G1.Task_G1_10.Assembly
import Verification.AxiomAudit

/-! Independent exact-type and axiom checks for the closed G1-10 delivery. -/

open FivePointEnergy FivePointEnergy.Contracts
open FivePointEnergy.TaskStatements.G1
open FivePointEnergy.Tasks.G1.Task_G1_10
open scoped ComplexConjugate InnerProductSpace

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


example : ∀ (X : Config 5), TumanovMinimizer X → EquatorRepresentation X →
    Congruent X tbp := Special.classify

example : FivePointEnergy.TaskStatements.G1.G1_10 := proof

example : ∀ {n : ℕ} (X Y : Fin n → E3),
    (∀ i j, ⟪X i,X j⟫_ℝ=⟪Y i,Y j⟫_ℝ) →
    ∃ Q : E3 ≃ₗᵢ[ℝ] E3, ∀ i, Q (X i)=Y i := Gram.orthogonal_transport

example : ∀ (Y : Config 5) (r : ℝ) (z : Fin 3 → ℂ),
    r ∈ Set.Ioo (-1:ℝ) 1 → (∀ i, ‖z i‖=1) → Function.Injective z →
    (∀ i, (Y i : E3)=Coordinates.points r z i) → TumanovMinimizer Y →
    Congruent Y tbp := Special.represented_minimizer

example : ∀ (Y : Config 5) (z : Fin 3 → ℂ), (∀ i, ‖z i‖=1) →
    (∀ i, (Y i : E3)=Coordinates.points 0 z i) → TumanovMinimizer Y →
    Congruent Y tbp := Geometry.zero_congruent

example : ∀ (Y : Config 5) (z : Fin 3 → ℂ), Function.Injective z →
    (∀ i, ‖z i‖=1) → (∀ i, (Y i : E3)=Coordinates.points (-(1:ℝ)/2) z i) →
    Moments.first z=1 → Moments.product z=1 → Congruent Y tbp := Geometry.half_congruent

example : ∀ (Y : Config 5) (r : ℝ) (z : Fin 3 → ℂ), r ∈ Set.Ioo (-1:ℝ) 1 →
    (∀ i, ‖z i‖=1) → (∀ i, (Y i : E3)=Coordinates.points r z i) → TumanovMinimizer Y →
    Moments.first z=((2*r+1:ℝ):ℂ) → Moments.product z=1 → Diagonal.cubic r=0 → False :=
  Geometry.cubic_excluded

#audit_axioms Coordinates.points_first
#audit_axioms Coordinates.balance
#audit_axioms Coordinates.pair_equations
#audit_axioms Coordinates.angular_equations
#audit_axioms Symmetric.quadratic_zero
#audit_axioms Symmetric.remainder_zero
#audit_axioms Symmetric.product_relations
#audit_axioms Symmetric.elimination_relations
#audit_axioms Moments.unit_coordinates
#audit_axioms Moments.unit_conj
#audit_axioms Moments.product_unit
#audit_axioms Moments.pair_sum
#audit_axioms Moments.newton
#audit_axioms Moments.cubic_roots
#audit_axioms Moments.second_coordinates
#audit_axioms Moments.angular_quartic
#audit_axioms Moments.stationary_moments
#audit_axioms Elimination.relations
#audit_axioms Elimination.real_parameters
#audit_axioms Elimination.normalized_branch
#audit_axioms Gram.orthogonal_transport
#audit_axioms Gram.congruent_of_gram
#audit_axioms Gram.tbp_inner
#audit_axioms Labels.extend_first
#audit_axioms Labels.extend_three
#audit_axioms Labels.extend_four
#audit_axioms Geometry.root_permutation
#audit_axioms Geometry.zero_inner
#audit_axioms Geometry.zero_congruent
#audit_axioms Geometry.energy_formula
#audit_axioms Geometry.energy_real
#audit_axioms Geometry.half_congruent
#audit_axioms Geometry.cubic_excluded
#audit_axioms Special.congruent_trans
#audit_axioms Special.minimizer_transfer
#audit_axioms Special.normalized_minimizer
#audit_axioms Special.flipped_congruent
#audit_axioms Special.flipped_coordinates
#audit_axioms Special.represented_minimizer
#audit_axioms Special.classify
#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_10.proof
