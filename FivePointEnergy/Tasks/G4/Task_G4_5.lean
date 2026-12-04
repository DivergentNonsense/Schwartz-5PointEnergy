module

public import FivePointEnergy.TaskStatements.G4
public import FivePointEnergy.Tasks.G4.Task_G4_5_Core
public import FivePointEnergy.Tasks.G4.Task_G4_5_Data
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# G4-5: the parameter derivative on the closed critical rectangle (Schwartz v4 §7.3)

Delivery for `FivePointEnergy.Tasks.G4.Task_G4_5.proof`, target path
`FivePointEnergy/Tasks/G4/Task_G4_5.lean`.

`TaskStatements.G4.G4_5`: for every `s ∈ [15, s₊]` and every `t ∈ criticalInterval`,
`deriv (fun u => difference u t) s < 0`. This is the first component of
`Contracts.EndgameNumericalCertificate`, and it replaces the uniform bound of v4 equation (105),
which fails at `s = 15, t = 55/64`; see erratum S26-001.

The derivative is `½ Σ_k c_k q_k(t) ^ (s/2) log q_k(t)` by `deriv_difference`. On the `8 × 8` grid
of the certificate each term is bounded by `Task_G4_5_Data`'s enclosures of `q_k ^ (s/2)` and
`log q_k`, and the certified rational sum is negative on every cell by `Data.cell_neg`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FivePointEnergy.Tasks.G4.Task_G4_5

open FivePointEnergy FivePointEnergy.Contracts FivePointEnergy.TaskStatements.G4
open FivePointEnergy.Tasks.G4.Task_G4_5.Data

/-! ### The certificate data as real numbers -/

abbrev rpowLoR (i j : Fin 8) (k : Fin 6) : ℝ := (rpowLo i j k : ℝ)

abbrev rpowHiR (i j : Fin 8) (k : Fin 6) : ℝ := (rpowHi i j k : ℝ)

abbrev logLoR (j : Fin 8) (k : Fin 6) : ℝ := (logLo j k : ℝ)

abbrev logHiR (j : Fin 8) (k : Fin 6) : ℝ := (logHi j k : ℝ)

/-! ### The certificate ranges agree with the real base ranges -/

theorem qLoR_eq (j : Fin 8) (k : Fin 6) : qLoR j k = (qLo j k : ℝ) := by
  fin_cases j <;> fin_cases k <;>
    simp [qLoR, qLo, aQ, bQ, tLo, tHi, tLoR, tHiR, oppositeBase, poleBase]

theorem qHiR_eq (j : Fin 8) (k : Fin 6) : qHiR j k = (qHi j k : ℝ) := by
  fin_cases j <;> fin_cases k <;>
    simp [qHiR, qHi, aQ, bQ, tLo, tHi, tLoR, tHiR, oppositeBase, poleBase]

/-- The reduced fraction `nLo i / dLo i` is the half of the `i`-th `s`-cell endpoint. -/
theorem uLo_eq (i : Fin 8) : (nLo i : ℝ) / (dLo i : ℝ) = sLoR i / 2 := by
  fin_cases i <;> simp [nLo, dLo, sLoR] <;> norm_num

theorem uHi_eq (i : Fin 8) : (nHi i : ℝ) / (dHi i : ℝ) = sHiR i / 2 := by
  fin_cases i <;> simp [nHi, dHi, sHiR] <;> norm_num

/-! ### The cell inequality instantiated with the certificate -/

theorem cell_bound_cert {t s : ℝ} {i j : Fin 8}
    (ht : t ∈ Set.Icc (tLoR j) (tHiR j)) (hs : s ∈ Set.Icc (sLoR i) (sHiR i)) :
    (1 / 2 : ℝ) * ∑ k : Fin 6, coeff k * base k t ^ (s / 2) * Real.log (base k t) < 0 := by
  have hbase (k : Fin 6) : base k t ∈ Set.Icc (qLo j k : ℝ) (qHi j k : ℝ) := by
    obtain ⟨h1, h2⟩ := base_mem ht k
    rw [← qLoR_eq j k, ← qHiR_eq j k]
    exact ⟨h1, h2⟩
  have hexp : s / 2 ∈ Set.Icc ((nLo i : ℝ) / (dLo i : ℝ)) ((nHi i : ℝ) / (dHi i : ℝ)) := by
    rw [uLo_eq i, uHi_eq i]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hrpow (k : Fin 6) : base k t ^ (s / 2) ∈
      Set.Icc (rpowLoR i j k) (rpowHiR i j k) :=
    rpowRectangleCheck_sound (rpow_cert i j k) (hbase k) hexp
  have hlog (k : Fin 6) : Real.log (base k t) ∈ Set.Icc (logLoR j k) (logHiR j k) :=
    logRectangleCheck_sound (log_cert j k) (hbase k)
  have hL (k : Fin 6) : 0 ≤ rpowLoR i j k := by
    exact_mod_cast rpowLo_nonneg i j k
  have hh (k : Fin 6) : logHiR j k ≤ 0 := by
    exact_mod_cast logHi_nonpos j k
  have hℓ (k : Fin 6) : logLoR j k ≤ 0 := by
    exact_mod_cast logLo_nonpos j k
  have hneg : 2 * rpowLoR i j 0 * logHiR j 0 + 4 * rpowLoR i j 1 * logHiR j 1 +
      4 * rpowLoR i j 2 * logHiR j 2 - 6 * rpowHiR i j 3 * logLoR j 3 -
      3 * rpowHiR i j 4 * logLoR j 4 - rpowHiR i j 5 * logLoR j 5 < 0 := by
    have h' : (2 : ℝ) * (rpowLo i j 0 : ℝ) * (logHi j 0 : ℝ) +
        4 * (rpowLo i j 1 : ℝ) * (logHi j 1 : ℝ) +
        4 * (rpowLo i j 2 : ℝ) * (logHi j 2 : ℝ) -
        6 * (rpowHi i j 3 : ℝ) * (logLo j 3 : ℝ) -
        3 * (rpowHi i j 4 : ℝ) * (logLo j 4 : ℝ) -
        (rpowHi i j 5 : ℝ) * (logLo j 5 : ℝ) < 0 := by
      exact_mod_cast cell_neg i j
    unfold rpowLoR rpowHiR logLoR logHiR
    exact h'
  exact cell_bound hrpow hlog hL hh hℓ hneg

/-! ### The delivery -/

theorem proof : FivePointEnergy.TaskStatements.G4.G4_5 := by
  intro s hs t ht
  have hs0 : 0 < s := by
    have : 15 ≤ s := hs.1
    linarith
  have ht0 : 0 < t := by
    have : t ∈ criticalInterval := ht
    unfold criticalInterval at this
    linarith [this.1]
  rw [deriv_difference hs0 ht0]
  exact cell_bound_cert (t_mem_tCell ht) (s_mem_sCell hs)

end FivePointEnergy.Tasks.G4.Task_G4_5

-- Local axiom audit (the project's `verify_task.py` repeats this on the delivered module).
#print axioms FivePointEnergy.Tasks.G4.Task_G4_5.proof
