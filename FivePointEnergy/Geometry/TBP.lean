module

public import FivePointEnergy.Geometry.Regions
public import FivePointEnergy.Geometry.EnergyFacts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FivePointEnergy

theorem avatar_tbpCenter : avatar (fromCoordinates tbpCenter) = tbp := rfl

def tbpChords : Fin 5 → Fin 5 → ℝ :=
  ![![0, 2, 4, 2, 2], ![2, 0, 2, 3, 3], ![4, 2, 0, 2, 2],
    ![2, 3, 2, 0, 3], ![2, 3, 2, 3, 0]]

theorem tbp_chord_table (i j : Fin 5) :
    chordSq (tbp i) (tbp j) = tbpChords i j := by
  have hr : (Real.sqrt 3 / 3) ^ 2 = (1 : ℝ) / 3 := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith
  refine Fin.lastCases ?_ (fun i => ?_) i
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [tbpChords, Fin.last]
    · rw [tbp, avatar_last, avatar_castSucc, chordSq_comm, chordSq_inverseStereo_northPole,
        plane_norm_sq]
      fin_cases j <;> norm_num [tbpChords, tbpAvatar, Fin.last, hr]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [tbp, avatar_last, avatar_castSucc, chordSq_inverseStereo_northPole, plane_norm_sq]
      fin_cases i <;> norm_num [tbpChords, tbpAvatar, Fin.last, hr]
    · rw [tbp, avatar_castSucc, avatar_castSucc, chordSq_inverseStereo, dist_eq_norm, plane_sub_norm_sq,
        plane_norm_sq, plane_norm_sq]
      fin_cases i <;> fin_cases j <;>
        norm_num [tbpChords, tbpAvatar, hr, sub_eq_add_neg, ← two_mul]
      all_goals (ring_nf at *; norm_num at *)

theorem tbp_valid : Valid tbp := by
  intro i j h
  have hc := tbp_chord_table i j
  rw [h, chordSq_self] at hc
  fin_cases i <;> fin_cases j <;> norm_num [tbpChords] at *

/-- Six chords of squared length two, three of length three, and an antipodal pair. -/
theorem energy_tbp (F : ℝ → ℝ) : energy F tbp = 6 * F 2 + 3 * F 3 + F 4 := by
  simp only [energy, tbp_chord_table, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [tbpChords]
  ring

end FivePointEnergy
