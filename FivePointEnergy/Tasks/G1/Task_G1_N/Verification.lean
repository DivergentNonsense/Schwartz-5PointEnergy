import FivePointEnergy.Tasks.G1.Task_G1_N.EnergyComparison
import FivePointEnergy.Tasks.G1.Task_G1_N
import Verification.AxiomAudit

/-! Full-type, axiom, and endpoint checks for negative-exponent energy interpolation. -/

open FivePointEnergy FivePointEnergy.Contracts
open FivePointEnergy.TaskStatements.G1
open FivePointEnergy.Tasks.G1.Task_G1_N
open FivePointEnergy.Tasks.G1.Task_G1_N.EnergyComparison
open Polynomial

example : ∀ s : ℝ, FivePointEnergy.TaskStatements.G1.Matching (-1) s
    (negativeInterpolant s) := Matching.matching

example : ∀ (s : ℝ) (C : Config 5), energy (interpolantPotential s) C =
    10 * negativeCoeff s 0 + negativeCoeff s 1 * energy (G 1) C +
    negativeCoeff s 2 * energy (G 2) C + negativeCoeff s 3 * energy (G 3) C +
    negativeCoeff s 4 * energy (G 5) C := energy_expansion

example : ∀ s ∈ Set.Ioo (-2 : ℝ) 0,
    energy (interpolantPotential s) tbp = energy (riesz s) tbp := tbp_energy

example : ∀ s : ℝ, PointwiseLower s (negativeInterpolant s) →
    ∀ C : Config 5, Valid C →
      energy (interpolantPotential s) C ≤ energy (riesz s) C := energy_le_riesz

example : TumanovMinimum → ∀ s ∈ Set.Ioo (-2 : ℝ) 0, ∀ C : Config 5,
    energy (G 3) tbp < energy (G 3) C → energy (G 5) tbp ≤ energy (G 5) C →
    energy (interpolantPotential s) tbp < energy (interpolantPotential s) C :=
  interpolant_strict

example : TumanovMinimum → ∀ s ∈ Set.Ioo (-2 : ℝ) 0,
    PointwiseLower s (negativeInterpolant s) → ∀ C : Config 5, Valid C →
    energy (G 3) tbp < energy (G 3) C → energy (G 5) tbp < energy (G 5) C →
    energy (riesz s) tbp < energy (riesz s) C := compare

example : TumanovMinimum →
    (∀ s ∈ Set.Ioo (-2 : ℝ) 0, FourSimpleRoots (psi s (negativeInterpolant s))) →
    (∀ s ∈ Set.Ioo (-2 : ℝ) 0, PointwiseLower s (negativeInterpolant s)) → G1_N :=
  assemble

-- The antipodal chord is included in the pointwise interval and the registration data.
example (s : ℝ) (hs : s ∈ Set.Ioo (-2 : ℝ) 0) :
    interpolantPotential s 4 = riesz s 4 := by
  simpa [interpolantPotential, matchingValue, rhs, riesz, not_lt.mpr hs.2.le, hs.2]
    using Matching.matching s (2 : Fin 5)

-- The algebraic registration extends to both endpoint exponents.
example : negativeInterpolant 0 = Polynomial.C (-1 : ℝ) := by
  norm_num [negativeInterpolant, negativeCoeff, negativeRows, rhs, Fin.sum_univ_five]

example : negativeInterpolant (-2) = Polynomial.X - Polynomial.C (4 : ℝ) := by
  norm_num [negativeInterpolant, negativeCoeff, negativeRows, rhs, Fin.sum_univ_five]
  ring

-- At s = -1 the signed potential is minus the square root of the squared chord.
example (u : ℝ) : riesz (-1) u = -(u ^ (1 / 2 : ℝ)) := by norm_num [riesz]

example (hT : TumanovMinimum)
    (hlower : PointwiseLower (-1) (negativeInterpolant (-1)))
    (C : Config 5) (hC : Valid C)
    (h3 : energy (G 3) tbp < energy (G 3) C)
    (h5 : energy (G 5) tbp < energy (G 5) C) :
    energy (riesz (-1)) tbp < energy (riesz (-1)) C :=
  compare hT (-1) (by norm_num) hlower C hC h3 h5

example : ∀ s : ℝ, FourRolleRoots (psi s (negativeInterpolant s)) :=
  PointwiseLower.fourRolleRoots

example : ∀ s ∈ Set.Ioo (-2 : ℝ) 0, FourSimpleRoots (psi s (negativeInterpolant s)) :=
  PointwiseLower.fourSimpleRoots

example : ∀ s ∈ Set.Ioo (-2 : ℝ) 0,
    FivePointEnergy.TaskStatements.G1.PointwiseLower s (negativeInterpolant s) :=
  PointwiseLower.pointwiseLower

-- Check the full unconditional certificate independently of the energy assumption.
example : ∀ s ∈ Set.Ioo (-2 : ℝ) 0,
    FivePointEnergy.TaskStatements.G1.Matching (-1) s (negativeInterpolant s) ∧
    (∀ i : Fin 4, 0 < negativeCoeff s i.succ) ∧
    0 < (psi s (negativeInterpolant s)).eval 0 ∧ (negativeInterpolant s).eval 4 < 0 ∧
    FourSimpleRoots (psi s (negativeInterpolant s)) ∧
    FivePointEnergy.TaskStatements.G1.PointwiseLower s (negativeInterpolant s) :=
  PointwiseLower.certificate

-- The analytic bound includes the antipodal chord without an energy hypothesis.
example (s : ℝ) (hs : s ∈ Set.Ioo (-2 : ℝ) 0) :
    (negativeInterpolant s).eval (4 - (2 : ℝ) ^ 2) ≤ riesz s ((2 : ℝ) ^ 2) :=
  PointwiseLower.pointwiseLower s hs 2 ⟨by norm_num, le_rfl⟩

example : FivePointEnergy.TaskStatements.G1.PointwiseLower (-1) (negativeInterpolant (-1)) :=
  PointwiseLower.pointwiseLower (-1) (by norm_num)

example : TumanovMinimum → G1_N :=
  PointwiseLower.proof_of_tumanov

#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_N.Matching.matching
#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_N.EnergyComparison.energy_expansion
#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_N.EnergyComparison.tbp_energy
#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_N.EnergyComparison.energy_le_riesz
#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_N.EnergyComparison.interpolant_strict
#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_N.EnergyComparison.compare
#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_N.EnergyComparison.assemble
#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_N.PointwiseLower.fourRolleRoots
#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_N.PointwiseLower.fourSimpleRoots
#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_N.PointwiseLower.pointwiseLower
#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_N.PointwiseLower.certificate
#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_N.PointwiseLower.proof_of_tumanov

#print axioms FivePointEnergy.Tasks.G1.Task_G1_N.EnergyComparison.assemble
#print axioms FivePointEnergy.Tasks.G1.Task_G1_N.PointwiseLower.proof_of_tumanov

example : TumanovMinimum → G1_N := FivePointEnergy.Tasks.G1.Task_G1_N.proof

#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_N.proof
