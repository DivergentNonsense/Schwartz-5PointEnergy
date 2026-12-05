module

public import FivePointEnergy.Tasks.G1.Task_G1_N.Matching
public import FivePointEnergy.Tasks.G1.Task_G1_N.CoefficientsAndOrigin
public import FivePointEnergy.Tasks.G1.Task_G1_N.DeltaPositive
public import FivePointEnergy.Prerequisites.TumanovInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # G1-N: from a pointwise interpolant to strict five-point energy comparison

The signed negative-exponent potential agrees with the interpolant on the TBP.
Positive coefficients and the weak G₁ and G₂ comparisons turn the strict G₃
comparison and weak G₅ comparison into a strict interpolant comparison.
Summing the pointwise lower bound transfers it to the signed power-law energy.

Reference: Richard Evan Schwartz, Divide and Conquer: A Distributed Approach to
Five Point Energy Minimization, arXiv:2301.05090v4 (2026), Theorem 3.14.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Polynomial

namespace FivePointEnergy.Tasks.G1.Task_G1_N.EnergyComparison

open FivePointEnergy.Contracts FivePointEnergy.TaskStatements.G1

/-- The polynomial interpolant expressed in the squared-chord variable. -/
def interpolantPotential (s u : ℝ) : ℝ := (negativeInterpolant s).eval (4 - u)

private theorem energy_add_mul (F H : ℝ → ℝ) (c : ℝ) (C : Config 5) :
    energy (fun u => F u + c * H u) C = energy F C + c * energy H C := by
  simp only [energy, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

private theorem energy_constant (a : ℝ) (C : Config 5) :
    energy (fun _ => a) C = 10 * a := by
  norm_num [energy, Fin.sum_univ_five]
  ring

/-- The constant term has multiplicity ten, and the other terms are G₁,G₂,G₃,G₅. -/
theorem energy_expansion (s : ℝ) (C : Config 5) :
    energy (interpolantPotential s) C = 10 * negativeCoeff s 0 +
      negativeCoeff s 1 * energy (G 1) C + negativeCoeff s 2 * energy (G 2) C +
      negativeCoeff s 3 * energy (G 3) C + negativeCoeff s 4 * energy (G 5) C := by
  have hp : interpolantPotential s = fun u =>
      (((negativeCoeff s 0 + negativeCoeff s 1 * G 1 u) +
        negativeCoeff s 2 * G 2 u) + negativeCoeff s 3 * G 3 u) +
        negativeCoeff s 4 * G 5 u := by
    funext u
    simp [interpolantPotential, negativeInterpolant, Fin.sum_univ_five, G]
  rw [hp, energy_add_mul, energy_add_mul, energy_add_mul, energy_add_mul, energy_constant]

/-- Registration gives exact agreement on the TBP's squared chord lengths 2,3,4. -/
theorem tbp_energy (s : ℝ) (hs : s ∈ Set.Ioo (-2 : ℝ) 0) :
    energy (interpolantPotential s) tbp = energy (riesz s) tbp := by
  have h2 : (negativeInterpolant s).eval 2 = -(2 : ℝ) ^ (-s / 2) := by
    simpa [matchingValue, rhs] using Matching.matching s (0 : Fin 5)
  have h1 : (negativeInterpolant s).eval 1 = -(3 : ℝ) ^ (-s / 2) := by
    simpa [matchingValue, rhs] using Matching.matching s (1 : Fin 5)
  have h0 : (negativeInterpolant s).eval 0 = -(4 : ℝ) ^ (-s / 2) := by
    simpa [matchingValue, rhs] using Matching.matching s (2 : Fin 5)
  rw [energy_tbp, energy_tbp]
  norm_num [interpolantPotential, riesz, not_lt.mpr hs.2.le, hs.2, h2, h1, h0]

/-- Positive chord lengths let the pointwise lower bound be summed over all ten pairs. -/
theorem energy_le_riesz (s : ℝ) (hlower : PointwiseLower s (negativeInterpolant s))
    (C : Config 5) (hC : Valid C) :
    energy (interpolantPotential s) C ≤ energy (riesz s) C := by
  unfold energy
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases hij : i < j
  · simp only [ite_eq_left hij]
    have hne : (C i : E3) ≠ (C j : E3) := by
      intro heq
      exact (ne_of_lt hij) (hC (Subtype.ext heq))
    have hpos : 0 < dist (C i : E3) (C j : E3) := dist_pos.mpr hne
    have hsq := chordSq_le_four (C i) (C j)
    have hle : dist (C i : E3) (C j : E3) ≤ 2 := by
      unfold chordSq at hsq
      nlinarith
    simpa [interpolantPotential, chordSq] using
      hlower (dist (C i : E3) (C j : E3)) ⟨hpos, hle⟩
  · simp [hij]

/-- Strict cubic comparison and weak quintic comparison suffice for the interpolant. -/
theorem interpolant_strict (hT : TumanovMinimum) (s : ℝ)
    (hs : s ∈ Set.Ioo (-2 : ℝ) 0) (C : Config 5)
    (h3 : energy (G 3) tbp < energy (G 3) C)
    (h5 : energy (G 5) tbp ≤ energy (G 5) C) :
    energy (interpolantPotential s) tbp < energy (interpolantPotential s) C := by
  have hc := (CoefficientsAndOrigin.proof s hs).1
  have hc1 : 0 < negativeCoeff s 1 := hc 0
  have hc2 : 0 < negativeCoeff s 2 := hc 1
  have hc3 : 0 < negativeCoeff s 3 := hc 2
  have hc5 : 0 < negativeCoeff s 4 := hc 3
  have h1 := mul_le_mul_of_nonneg_left (energy_G1_tbp_le C) hc1.le
  have h2 := mul_le_mul_of_nonneg_left (hT C).1 hc2.le
  have h3' := mul_lt_mul_of_pos_left h3 hc3
  have h5' := mul_le_mul_of_nonneg_left h5 hc5.le
  rw [energy_expansion, energy_expansion]
  linarith

/-- The conditional comparison has the exact two strict inputs of G1_N.compare. -/
theorem compare (hT : TumanovMinimum) (s : ℝ) (hs : s ∈ Set.Ioo (-2 : ℝ) 0)
    (hlower : PointwiseLower s (negativeInterpolant s)) (C : Config 5) (hC : Valid C)
    (h3 : energy (G 3) tbp < energy (G 3) C)
    (h5 : energy (G 5) tbp < energy (G 5) C) :
    energy (riesz s) tbp < energy (riesz s) C := by
  calc
    energy (riesz s) tbp = energy (interpolantPotential s) tbp := (tbp_energy s hs).symm
    _ < energy (interpolantPotential s) C := interpolant_strict hT s hs C h3 h5.le
    _ ≤ energy (riesz s) C := energy_le_riesz s hlower C hC

/-- The two analytic statements and Tumanov's comparison assemble the public task. -/
theorem assemble (hT : TumanovMinimum)
    (hroots : ∀ s ∈ Set.Ioo (-2 : ℝ) 0, FourSimpleRoots (psi s (negativeInterpolant s)))
    (hlower : ∀ s ∈ Set.Ioo (-2 : ℝ) 0, PointwiseLower s (negativeInterpolant s)) :
    G1_N := by
  constructor
  · intro s hs
    have hc := CoefficientsAndOrigin.proof s hs
    exact ⟨Matching.matching s, hc.1, DeltaPositive.proof s hs, hc.2,
      hroots s hs, hlower s hs⟩
  · intro s hs C hC h3 h5
    exact compare hT s hs (hlower s hs) C hC h3 h5

end FivePointEnergy.Tasks.G1.Task_G1_N.EnergyComparison
