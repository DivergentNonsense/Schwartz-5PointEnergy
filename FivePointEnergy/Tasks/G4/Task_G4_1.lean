module

public import FivePointEnergy.TaskStatements.G4
public import FivePointEnergy.Geometry.TBP
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G4-1: symmetric coordinates, chord lengths and energy (Schwartz v4 §3.5, §7.1–7.2)

Delivery for `FivePointEnergy.Tasks.G4.Task_G4_1.proof`, target path
`FivePointEnergy/Tasks/G4/Task_G4_1.lean`.

The axis-symmetric configuration `avatar (axisParameters x y)` has planar points
`(x, 0), (0, -y), (-x, 0), (0, y)` (labels 0–3) and the north pole (label 4). For `x, y > 0` the
four planar points are pairwise distinct, so the avatar is valid (`axis_valid_of_pos`). Its squared
chord lengths, written as inverse bases, split into five classes:

| pairs | multiplicity | inverse squared chord |
| ----- | ------------ | --------------------- |
| antipodal `(0, 2)`, `(1, 3)` | `1`, `1` | `oppositeBase x`, `oppositeBase y` |
| north pole `(0, 4)`, `(2, 4)` | `2` | `poleBase x` |
| north pole `(1, 4)`, `(3, 4)` | `2` | `poleBase y` |
| cross `(0, 1)`, `(0, 3)`, `(2, 1)`, `(2, 3)` | `4` | `crossBase x y` |

so for `s > 0`,
`axisEnergy s x y = oppositeBase x ^ (s/2) + oppositeBase y ^ (s/2) + otherPairEnergy s x y`.
On the diagonal `crossBase t t = 2 * oppositeBase t`, which gives the diagonal (pyramid) energy
and the Riesz energy of the triangular bipyramid. The map
`diagonalMap x y = (x + y + (x - y) ^ 2) / 2` lies between `min x y` and `max x y`, sends the
critical square `I × I` into `I`, and fixes the diagonal.

The proofs are self-contained modulo the merged geometry interface (G0-1) and `energy_tbp`; the
auxiliary lemmas `riesz_inv`, `crossBase_self` and `tbp_energy_riesz` of `Task_G4_10` are reproved
here so that this module does not import the G4-10 certificate tables.
-/

@[expose] public section

noncomputable section

namespace FivePointEnergy.Tasks.G4.Task_G4_1

open FivePointEnergy.TaskStatements.G4 (oppositeBase poleBase crossBase otherPairEnergy)
open FivePointEnergy.Contracts (diagonalMap difference)

/-! ### The chord table of the axis-symmetric configuration -/

/-- Squared chord lengths of `avatar (axisParameters x y)`, written as inverse bases; label 4 is
the north pole. Points 0 and 2 (resp. 1 and 3) are antipodal, the other four planar pairs are the
cross pairs, and every planar point is joined to the north pole. -/
def axisChords (x y : ℝ) : Fin 5 → Fin 5 → ℝ :=
  ![![0, (crossBase x y)⁻¹, (oppositeBase x)⁻¹, (crossBase x y)⁻¹, (poleBase x)⁻¹],
    ![(crossBase x y)⁻¹, 0, (crossBase x y)⁻¹, (oppositeBase y)⁻¹, (poleBase y)⁻¹],
    ![(oppositeBase x)⁻¹, (crossBase x y)⁻¹, 0, (crossBase x y)⁻¹, (poleBase x)⁻¹],
    ![(crossBase x y)⁻¹, (oppositeBase y)⁻¹, (crossBase x y)⁻¹, 0, (poleBase y)⁻¹],
    ![(poleBase x)⁻¹, (poleBase y)⁻¹, (poleBase x)⁻¹, (poleBase y)⁻¹, 0]]

theorem axis_chord_table (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (i j : Fin 5) :
    chordSq (avatar (axisParameters x y) i) (avatar (axisParameters x y) j) = axisChords x y i j := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [axisChords]
    · rw [avatar_last, avatar_castSucc, chordSq_comm, chordSq_inverseStereo_northPole,
        plane_norm_sq]
      fin_cases j <;> norm_num [axisParameters, axisChords, Fin.last, poleBase, inv_div]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [avatar_last, avatar_castSucc, chordSq_inverseStereo_northPole, plane_norm_sq]
      fin_cases i <;> norm_num [axisParameters, axisChords, Fin.last, poleBase, inv_div]
    · rw [avatar_castSucc, avatar_castSucc, chordSq_inverseStereo, dist_eq_norm, plane_sub_norm_sq,
        plane_norm_sq, plane_norm_sq]
      fin_cases i <;> fin_cases j <;>
        norm_num [axisParameters, axisChords, crossBase, oppositeBase] <;>
        field_simp <;> ring

/-! ### Validity of the axis-symmetric configuration -/

/-- For positive parameters the four planar points `(x,0), (0,-y), (-x,0), (0,y)` are pairwise
distinct, hence the avatar is valid. -/
theorem axis_valid_of_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Valid (avatar (axisParameters x y)) := by
  rw [valid_avatar_iff]
  intro i j heq
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | have h₀ := congrArg (fun p : Plane => p 0) heq
      have h₁ := congrArg (fun p : Plane => p 1) heq
      norm_num [axisParameters] at h₀ h₁
      linarith

/-- Every parameter of the broad interval is positive. -/
theorem broadInterval_pos {x : ℝ} (hx : x ∈ broadInterval) : 0 < x :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 43 / 64) (Set.mem_Icc.mp hx).1

theorem axis_valid {x y : ℝ} (hx : x ∈ broadInterval) (hy : y ∈ broadInterval) :
    Valid (avatar (axisParameters x y)) :=
  axis_valid_of_pos (broadInterval_pos hx) (broadInterval_pos hy)

/-! ### The bases and the energy -/

/-- The Riesz potential of the inverse of a base, for a positive exponent. -/
theorem riesz_inv {s q : ℝ} (hs : 0 < s) : riesz s q⁻¹ = q ^ (s / 2) := by
  unfold riesz
  rw [ite_eq_left hs, neg_div, Real.rpow_neg_eq_inv_rpow, inv_inv]

theorem oppositeBase_pos {x : ℝ} (hx : 0 < x) : 0 < oppositeBase x := by
  unfold oppositeBase
  positivity

theorem poleBase_pos (x : ℝ) : 0 < poleBase x := by
  unfold poleBase
  positivity

theorem crossBase_pos {x y : ℝ} (hx : 0 < x) : 0 < crossBase x y := by
  unfold crossBase
  positivity

theorem crossBase_comm (x y : ℝ) : crossBase x y = crossBase y x := by
  unfold crossBase
  ring

/-- On the diagonal the cross base is twice the opposite base. -/
theorem crossBase_self (t : ℝ) : crossBase t t = 2 * oppositeBase t := by
  unfold crossBase oppositeBase
  field_simp
  ring

/-- The energy of the axis-symmetric configuration: one antipodal pair for each of `x` and `y`,
two north-pole chords for each, and four cross pairs. -/
theorem axis_energy (s x y : ℝ) (hs : 0 < s) (hx : 0 < x) (hy : 0 < y) :
    axisEnergy s x y =
      oppositeBase x ^ (s / 2) + oppositeBase y ^ (s / 2) + otherPairEnergy s x y := by
  unfold axisEnergy
  simp only [energy, axis_chord_table x y hx hy, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [axisChords]
  simp only [riesz_inv hs, otherPairEnergy]
  ring

/-- The energy is symmetric in the two parameters. -/
theorem axisEnergy_symm (s x y : ℝ) (hs : 0 < s) (hx : 0 < x) (hy : 0 < y) :
    axisEnergy s x y = axisEnergy s y x := by
  rw [axis_energy s x y hs hx hy, axis_energy s y x hs hy hx]
  simp only [otherPairEnergy]
  rw [crossBase_comm y x]
  ring

/-- The diagonal energy `diagonalEnergy s t = axisEnergy s t t`. -/
theorem diagonal_energy (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    diagonalEnergy s t =
      2 * oppositeBase t ^ (s / 2) + 4 * poleBase t ^ (s / 2) + 4 * crossBase t t ^ (s / 2) := by
  unfold diagonalEnergy
  rw [axis_energy s t t hs ht ht]
  simp only [otherPairEnergy]
  ring

/-- The Riesz energy of the triangular bipyramid: six chords of squared length two, three of
squared length three, one antipodal pair. -/
theorem tbp_energy_riesz (s : ℝ) (hs : 0 < s) :
    energy (riesz s) tbp =
      6 * (1 / 2 : ℝ) ^ (s / 2) + 3 * (1 / 3 : ℝ) ^ (s / 2) + (1 / 4 : ℝ) ^ (s / 2) := by
  rw [energy_tbp]
  have key (q : ℝ) : riesz s q = q⁻¹ ^ (s / 2) := by
    conv_lhs => rw [← inv_inv q]
    exact riesz_inv hs
  rw [key 2, key 3, key 4]
  simp only [one_div]

/-- The difference `difference s t` of the diagonal energy and the bipyramid energy. -/
theorem difference_formula (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    difference s t =
      2 * oppositeBase t ^ (s / 2) + 4 * poleBase t ^ (s / 2) + 4 * crossBase t t ^ (s / 2) -
        (6 * (1 / 2 : ℝ) ^ (s / 2) + 3 * (1 / 3 : ℝ) ^ (s / 2) + (1 / 4 : ℝ) ^ (s / 2)) := by
  unfold difference
  rw [diagonal_energy s t hs ht, tbp_energy_riesz s hs]

/-! ### The diagonal map -/

theorem diagonalMap_comm (x y : ℝ) : diagonalMap x y = diagonalMap y x := by
  unfold diagonalMap
  ring

theorem diagonalMap_fixed (t : ℝ) : diagonalMap t t = t := by
  unfold diagonalMap
  ring

/-- If `x ≤ y` and the gap is at most one, then `diagonalMap x y` lies between `x` and `y`. -/
theorem diagonalMap_between_of_le {x y : ℝ} (h : x ≤ y) (hη : y - x ≤ 1) :
    x ≤ diagonalMap x y ∧ diagonalMap x y ≤ y := by
  have hsq : 0 ≤ (x - y) ^ 2 := sq_nonneg _
  have hprod : 0 ≤ (y - x) * (1 - (y - x)) := mul_nonneg (by linarith) (by linarith)
  constructor <;> unfold diagonalMap <;> nlinarith

theorem diagonal_between {x y : ℝ} (hx : x ∈ criticalInterval) (hy : y ∈ criticalInterval) :
    diagonalMap x y ∈ Set.Icc (min x y) (max x y) := by
  obtain ⟨hxl, hxu⟩ := Set.mem_Icc.mp hx
  obtain ⟨hyl, hyu⟩ := Set.mem_Icc.mp hy
  have hgap : (56 : ℝ) / 64 - 55 / 64 ≤ 1 := by norm_num
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact Set.mem_Icc.mpr (diagonalMap_between_of_le h (by linarith))
  · rw [min_eq_right h, max_eq_left h, diagonalMap_comm]
    exact Set.mem_Icc.mpr (diagonalMap_between_of_le h (by linarith))

/-- The diagonal map sends the critical square into the critical interval. -/
theorem diagonalMap_mem_criticalInterval {x y : ℝ} (hx : x ∈ criticalInterval)
    (hy : y ∈ criticalInterval) : diagonalMap x y ∈ criticalInterval := by
  obtain ⟨hzl, hzu⟩ := Set.mem_Icc.mp (diagonal_between hx hy)
  obtain ⟨hxl, hxu⟩ := Set.mem_Icc.mp hx
  obtain ⟨hyl, hyu⟩ := Set.mem_Icc.mp hy
  exact Set.mem_Icc.mpr ⟨le_trans (le_min hxl hyl) hzl, le_trans hzu (max_le hxu hyu)⟩

/-! ### The task -/

theorem proof : FivePointEnergy.TaskStatements.G4.G4_1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fun x hx y hy => axis_valid hx hy
  · exact fun x y s hx hy hs => axis_energy s x y hs hx hy
  · exact fun t _ => crossBase_self t
  · exact fun x hx y hy => diagonal_between hx hy
  · exact fun t _ => diagonalMap_fixed t

end FivePointEnergy.Tasks.G4.Task_G4_1

-- Local axiom audit (the project's `verify_task.py` repeats this on the delivered module).
#print axioms FivePointEnergy.Tasks.G4.Task_G4_1.proof
