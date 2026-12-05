import FivePointEnergy.Tasks.G1.Task_G1_4
import Verification.AxiomAudit

/-! Independent full-type, axiom, interval, and chord-endpoint checks for G1-4. -/

open FivePointEnergy FivePointEnergy.Contracts
open FivePointEnergy.TaskStatements.G1
open FivePointEnergy.Tasks.G1.Task_G1_4

example : G1_2 → G1_10 → G1_4 := proof

example : ∀ s ∈ Set.Icc (6 : ℝ) 16,
    PointwiseLower s (interpolant .middle s) := middle_lower

example : ∀ (c : Case) (s : ℝ), s ∈ c.interval →
    PointwiseLower s (interpolant c s) := pointwise_lower

example : ∀ (c : Case) (s : ℝ), s ∈ c.interval → 0 < s := exponent_pos

example : G1_2 → G1_10 → ∀ c : Case,
    Interpolates (Energy.leftPotential c) (Energy.rightPotential c) c.interval :=
  case_interpolates

example : ∀ (c : Case) (s : ℝ) (C : Config 5),
    energy (Energy.interpolantPotential c s) C = 10 * coeff c s 0 +
      coeff c s 1 * energy (G 1) C + coeff c s 2 * energy (G 2) C +
      coeff c s 3 * energy (Energy.leftPotential c).potential C +
      coeff c s 4 * energy (Energy.rightPotential c).potential C := Energy.energy_expansion

example : ∀ (c : Case) (s : ℝ), 0 < s →
    energy (Energy.interpolantPotential c s) tbp = energy (riesz s) tbp := Energy.tbp_energy

example : ∀ (c : Case) (s : ℝ), PointwiseLower s (interpolant c s) →
    ∀ C : Config 5, Valid C →
      energy (Energy.interpolantPotential c s) C ≤ energy (riesz s) C := Energy.energy_le_riesz

example : ∀ (c : Case) (s : ℝ), (∀ i : Fin 4, 0 < coeff c s i.succ) → G1_10 →
    ∀ C : Config 5,
    energy (Energy.leftPotential c).potential tbp < energy (Energy.leftPotential c).potential C →
    energy (Energy.rightPotential c).potential tbp < energy (Energy.rightPotential c).potential C →
    energy (Energy.interpolantPotential c s) tbp < energy (Energy.interpolantPotential c s) C :=
  Energy.interpolant_strict

example : ∀ (c : Case) (s : ℝ), 0 < s → (∀ i : Fin 4, 0 < coeff c s i.succ) →
    PointwiseLower s (interpolant c s) → G1_10 → ∀ C : Config 5, Valid C →
    energy (Energy.leftPotential c).potential tbp < energy (Energy.leftPotential c).potential C →
    energy (Energy.rightPotential c).potential tbp < energy (Energy.rightPotential c).potential C →
    energy (riesz s) tbp < energy (riesz s) C := Energy.compare

-- The conclusion retains exactly the three public potential pairs and full intervals.
example (hP : G1_2) (hT : G1_10) : Interpolates .g4 .g6 (Set.Ioc 0 6) :=
  (proof hP hT).1
example (hP : G1_2) (hT : G1_10) : Interpolates .g5 .g10SharpSharp (Set.Icc 6 13) :=
  (proof hP hT).2.1
example (hP : G1_2) (hT : G1_10) : Interpolates .g5Flat .g10Sharp (Set.Icc 13 sPlus) :=
  (proof hP hT).2.2

-- Both adjacent cases retain their shared closed endpoint.
example (hP : G1_2) (hT : G1_10) : ∀ C : Config 5, Valid C →
    energy Auxiliary.g4.potential tbp < energy Auxiliary.g4.potential C →
    energy Auxiliary.g6.potential tbp < energy Auxiliary.g6.potential C →
    energy (riesz 6) tbp < energy (riesz 6) C := (proof hP hT).1 6 (by norm_num)

example (hP : G1_2) (hT : G1_10) : ∀ C : Config 5, Valid C →
    energy Auxiliary.g5.potential tbp < energy Auxiliary.g5.potential C →
    energy Auxiliary.g10SharpSharp.potential tbp < energy Auxiliary.g10SharpSharp.potential C →
    energy (riesz 6) tbp < energy (riesz 6) C := (proof hP hT).2.1 6 (by norm_num)

example (hP : G1_2) (hT : G1_10) : ∀ C : Config 5, Valid C →
    energy Auxiliary.g5.potential tbp < energy Auxiliary.g5.potential C →
    energy Auxiliary.g10SharpSharp.potential tbp < energy Auxiliary.g10SharpSharp.potential C →
    energy (riesz 13) tbp < energy (riesz 13) C := (proof hP hT).2.1 13 (by norm_num)

example (hP : G1_2) (hT : G1_10) : ∀ C : Config 5, Valid C →
    energy Auxiliary.g5Flat.potential tbp < energy Auxiliary.g5Flat.potential C →
    energy Auxiliary.g10Sharp.potential tbp < energy Auxiliary.g10Sharp.potential C →
    energy (riesz 13) tbp < energy (riesz 13) C := (proof hP hT).2.2 13 (by norm_num [sPlus])

example (hP : G1_2) (hT : G1_10) : ∀ C : Config 5, Valid C →
    energy Auxiliary.g5Flat.potential tbp < energy Auxiliary.g5Flat.potential C →
    energy Auxiliary.g10Sharp.potential tbp < energy Auxiliary.g10Sharp.potential C →
    energy (riesz sPlus) tbp < energy (riesz sPlus) C :=
  (proof hP hT).2.2 sPlus (by norm_num [sPlus])

-- Positive exponents and the antipodal chord use the signed potential's correct branch.
example (u : ℝ) : riesz 6 u = u ^ (-3 : ℝ) := by norm_num [riesz]
example : (0 : ℝ) ∉ Case.low.interval := by norm_num [Case.interval]
example : sPlus < 16 := by norm_num [sPlus]
example (c : Case) (s : ℝ) (hs : 0 < s) :
    (interpolant c s).eval 0 = riesz s 4 := by
  simpa [matchingValue, rhs, riesz, hs] using
    FivePointEnergy.Tasks.G1.Task_G1_1.proof.matching c s (2 : Fin 5)

#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_4.Energy.energy_expansion
#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_4.Energy.tbp_energy
#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_4.Energy.energy_le_riesz
#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_4.Energy.interpolant_strict
#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_4.Energy.compare
#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_4.middle_lower
#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_4.pointwise_lower
#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_4.exponent_pos
#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_4.case_interpolates
#audit_axioms FivePointEnergy.Tasks.G1.Task_G1_4.proof

#print axioms FivePointEnergy.Tasks.G1.Task_G1_4.proof
