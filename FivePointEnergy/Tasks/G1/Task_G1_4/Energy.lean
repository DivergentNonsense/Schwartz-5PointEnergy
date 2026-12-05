module

public import FivePointEnergy.TaskStatements.G1
public import FivePointEnergy.Tasks.G1.Task_G1_1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Five-point energy comparison for each of Schwartz's three interpolation bases.
The constant coefficient contributes ten times its value. Registration fixes the
TBP energy, and the pointwise lower bound is summed only on positive chords.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Polynomial

namespace FivePointEnergy.Tasks.G1.Task_G1_4.Energy

open FivePointEnergy.Contracts FivePointEnergy.TaskStatements.G1

def leftPotential : Case → Auxiliary
  | .low => .g4
  | .middle => .g5
  | .high => .g5Flat

def rightPotential : Case → Auxiliary
  | .low => .g6
  | .middle => .g10SharpSharp
  | .high => .g10Sharp

def interpolantPotential (c : Case) (s u : ℝ) : ℝ := (interpolant c s).eval (4 - u)

private theorem energy_add_mul (F H : ℝ → ℝ) (a : ℝ) (C : Config 5) :
    energy (fun u => F u + a * H u) C = energy F C + a * energy H C := by
  simp only [energy, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

private theorem energy_constant (a : ℝ) (C : Config 5) :
    energy (fun _ => a) C = 10 * a := by
  norm_num [energy, Fin.sum_univ_five]
  ring

/-- Each registered polynomial basis gives the corresponding pair of auxiliary potentials. -/
theorem energy_expansion (c : Case) (s : ℝ) (C : Config 5) :
    energy (interpolantPotential c s) C = 10 * coeff c s 0 +
      coeff c s 1 * energy (G 1) C + coeff c s 2 * energy (G 2) C +
      coeff c s 3 * energy (leftPotential c).potential C +
      coeff c s 4 * energy (rightPotential c).potential C := by
  have hp : interpolantPotential c s = fun u =>
      (((coeff c s 0 + coeff c s 1 * G 1 u) + coeff c s 2 * G 2 u) +
        coeff c s 3 * (leftPotential c).potential u) +
        coeff c s 4 * (rightPotential c).potential u := by
    funext u
    cases c <;> simp [interpolantPotential, interpolant, Case.basis,
      Fin.sum_univ_five, leftPotential, rightPotential, Auxiliary.potential, G]
  rw [hp, energy_add_mul, energy_add_mul, energy_add_mul, energy_add_mul, energy_constant]

/-- The three value registrations give exact agreement on the TBP. -/
theorem tbp_energy (c : Case) (s : ℝ) (hs : 0 < s) :
    energy (interpolantPotential c s) tbp = energy (riesz s) tbp := by
  have h2 : (interpolant c s).eval 2 = (2 : ℝ) ^ (-s / 2) := by
    simpa [matchingValue, rhs] using Task_G1_1.proof.matching c s (0 : Fin 5)
  have h1 : (interpolant c s).eval 1 = (3 : ℝ) ^ (-s / 2) := by
    simpa [matchingValue, rhs] using Task_G1_1.proof.matching c s (1 : Fin 5)
  have h0 : (interpolant c s).eval 0 = (4 : ℝ) ^ (-s / 2) := by
    simpa [matchingValue, rhs] using Task_G1_1.proof.matching c s (2 : Fin 5)
  rw [energy_tbp, energy_tbp]
  norm_num [interpolantPotential, riesz, hs, h2, h1, h0]

/-- Validity places each counted chord in the exact interval `(0,2]`. -/
theorem energy_le_riesz (c : Case) (s : ℝ)
    (hlower : PointwiseLower s (interpolant c s)) (C : Config 5) (hC : Valid C) :
    energy (interpolantPotential c s) C ≤ energy (riesz s) C := by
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

/-- Positive coefficients transfer the two strict auxiliary comparisons to the interpolant. -/
theorem interpolant_strict (c : Case) (s : ℝ)
    (hc : ∀ i : Fin 4, 0 < coeff c s i.succ) (hT : G1_10) (C : Config 5)
    (hA : energy (leftPotential c).potential tbp < energy (leftPotential c).potential C)
    (hB : energy (rightPotential c).potential tbp < energy (rightPotential c).potential C) :
    energy (interpolantPotential c s) tbp < energy (interpolantPotential c s) C := by
  have hc1 : 0 < coeff c s 1 := hc 0
  have hc2 : 0 < coeff c s 2 := hc 1
  have hc3 : 0 < coeff c s 3 := hc 2
  have hc4 : 0 < coeff c s 4 := hc 3
  have h1 := mul_le_mul_of_nonneg_left (energy_G1_tbp_le C) hc1.le
  have h2 := mul_le_mul_of_nonneg_left (hT C).1 hc2.le
  have h3 := mul_lt_mul_of_pos_left hA hc3
  have h4 := mul_lt_mul_of_pos_left hB hc4
  rw [energy_expansion, energy_expansion]
  linarith

/-- Pointwise interpolation and a strict interpolant comparison imply strict Riesz comparison. -/
theorem compare (c : Case) (s : ℝ) (hs : 0 < s)
    (hc : ∀ i : Fin 4, 0 < coeff c s i.succ)
    (hlower : PointwiseLower s (interpolant c s)) (hT : G1_10)
    (C : Config 5) (hC : Valid C)
    (hA : energy (leftPotential c).potential tbp < energy (leftPotential c).potential C)
    (hB : energy (rightPotential c).potential tbp < energy (rightPotential c).potential C) :
    energy (riesz s) tbp < energy (riesz s) C := by
  calc
    energy (riesz s) tbp = energy (interpolantPotential c s) tbp := (tbp_energy c s hs).symm
    _ < energy (interpolantPotential c s) C := interpolant_strict c s hc hT C hA hB
    _ ≤ energy (riesz s) C := energy_le_riesz c s hlower C hC

end FivePointEnergy.Tasks.G1.Task_G1_4.Energy
