module

public import FivePointEnergy.Tasks.G2.Task_G2_5.Quadratic.Derivatives
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A checked `LDLᵀ` decomposition certifies that the quadratic Hessian is at least the identity. -/

public section

open scoped BigOperators

namespace FivePointEnergy.Tasks.G2.Task_G2_5.Quadratic

open FivePointEnergy.TaskStatements.G2 FivePointEnergy.Tasks.G2.Task_G2_3

private def lower : Fin 7 → Fin 7 → Quad :=
  ![![1, 0, 0, 0, 0, 0, 0],
    ![scalar (-6/11), 1, 0, 0, 0, 0, 0],
    ![⟨0, -6/11⟩, ⟨0, -9/112⟩, 1, 0, 0, 0, 0],
    ![0, scalar (-33/224), ⟨0, 309/1366⟩, 1, 0, 0, 0],
    ![0, ⟨0, 33/224⟩, scalar (417/1366), ⟨0, -2187/17407⟩, 1, 0, 0],
    ![scalar (-6/11), scalar (9/64), ⟨0, -315/2732⟩, scalar (-105/206), ⟨0, -222573/200992⟩, 1, 0],
    ![⟨0, 6/11⟩, ⟨0, 9/112⟩, scalar (-207/683), ⟨0, -102/169⟩, scalar (46659/50248),
      ⟨0, 5436/14701⟩, 1]]

private def diagonal : Fin 7 → ℚ :=
  ![11, 448/11, 683/28, 17407/2732, 100496/17407, 6453739/401984, 53303/14701]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ldlt_check (i j : Fin 7) :
    centerQ ![i, j] - (if i = j then 1 else 0) =
      ∑ k : Fin 7, lower i k * scalar (diagonal k) * lower j k := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem hessian_entry (i j : Fin 7) :
    mixedPartial ![i, j] chartEnergy tbpCenter - (if i = j then 1 else 0) =
      ∑ k : Fin 7, realValue (lower i k) * (diagonal k : ℝ) * realValue (lower j k) := by
  have h := congrArg realValue (ldlt_check i j)
  simp only [map_sub, centerQ_sound, map_sum, map_mul, realValue_scalar, apply_ite,
    map_one, map_zero] at h
  by_cases heq : i = j <;> simpa only [heq, ite_true, ite_false] using h

private theorem diagonal_nonneg (k : Fin 7) : 0 ≤ (diagonal k : ℝ) := by
  fin_cases k <;> norm_num [diagonal, Matrix.cons_val]

private theorem quadratic_sos (v : Coordinates) :
    (∑ i : Fin 7, ∑ j : Fin 7,
      v i * (mixedPartial ![i, j] chartEnergy tbpCenter - (if i = j then 1 else 0)) * v j) =
      ∑ k : Fin 7, (diagonal k : ℝ) * (∑ i : Fin 7, realValue (lower i k) * v i) ^ 2 := by
  have hsq (k : Fin 7) : (∑ i : Fin 7, realValue (lower i k) * v i) ^ 2 =
      ∑ i : Fin 7, ∑ j : Fin 7, (realValue (lower i k) * v i) * (realValue (lower j k) * v j) := by
    rw [sq, Finset.sum_mul_sum]
  simp only [hessian_entry, hsq, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm_cycle]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring

theorem hessian_margin (v : Coordinates) :
    ∑ i : Fin 7, v i ^ 2 ≤
      ∑ i : Fin 7, ∑ j : Fin 7, v i * mixedPartial ![i, j] chartEnergy tbpCenter * v j := by
  have hdiag :
      (∑ i : Fin 7, ∑ j : Fin 7, v i * (if i = j then 1 else 0) * v j) =
        ∑ i : Fin 7, v i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_ite, ite_mul, sq]
  have hsplit (i j : Fin 7) :
      v i * mixedPartial ![i, j] chartEnergy tbpCenter * v j -
        v i * (if i = j then 1 else 0) * v j =
      v i * (mixedPartial ![i, j] chartEnergy tbpCenter - (if i = j then 1 else 0)) * v j := by
    ring
  have heq :
      (∑ i : Fin 7, ∑ j : Fin 7, v i * mixedPartial ![i, j] chartEnergy tbpCenter * v j) -
        (∑ i : Fin 7, v i ^ 2) =
        ∑ k : Fin 7, (diagonal k : ℝ) * (∑ i : Fin 7, realValue (lower i k) * v i) ^ 2 := by
    rw [← hdiag, ← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib, hsplit, quadratic_sos]
  exact sub_nonneg.mp <| heq.symm ▸
    (Finset.sum_nonneg fun k _ => mul_nonneg (diagonal_nonneg k) (sq_nonneg _))

end FivePointEnergy.Tasks.G2.Task_G2_5.Quadratic
