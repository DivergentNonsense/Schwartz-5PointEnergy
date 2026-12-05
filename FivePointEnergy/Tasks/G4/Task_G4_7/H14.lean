module

public import FivePointEnergy.Tasks.G4.Task_G4_7.Common
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G4-7: the exponent-14 certificate (`n = 7`)

The convexity remainder of `poleBase ^ 7` is written as the explicit sum of nonnegative terms
`R7`, which discharges the hypothesis of the cell theorem `Common.delta_ge`, and
`B 7 L U > 1 / 10000` on each of the 32 closed cells of the subdivision of `I`.
Hence `Δ H_14 ≥ 0` on `I × I`, strictly off the diagonal.
-/

@[expose] public section

noncomputable section

namespace FivePointEnergy.Tasks.G4.Task_G4_7.H14

open FivePointEnergy (criticalInterval)
open FivePointEnergy.TaskStatements.G4 (poleBase crossBase otherPairEnergy)
open FivePointEnergy.Contracts (diagonalMap)
open FivePointEnergy.Tasks.G4.Task_G4_1 (poleBase_pos)
open FivePointEnergy.Tasks.G4.Task_G4_7.Common

/-- The convexity remainder of `poleBase ^ 7` in mean/deviation coordinates: with
`e = d ^ 2 / 4` and `v = m * d / 2` one has `poleBase (m ± d) = poleBase m + e ± v`, and the
remainder `poleBase (m + d) ^ 7 + poleBase (m - d) ^ 7 - 2 poleBase m ^ 7 - Fpp 7 m d ^ 2`
equals `R7 m d`. -/
def R7 (m d : ℝ) : ℝ :=
  42 * m ^ 2 * (d ^ 2 / 4) * ((poleBase m + d ^ 2 / 4) ^ 5 - poleBase m ^ 5)
    + 70 * (poleBase m + d ^ 2 / 4) ^ 3 * (m * d / 2) ^ 4
    + 14 * (poleBase m + d ^ 2 / 4) * (m * d / 2) ^ 6
    + 2 * (21 * poleBase m ^ 5 * (d ^ 2 / 4) ^ 2 + 35 * poleBase m ^ 4 * (d ^ 2 / 4) ^ 3
          + 35 * poleBase m ^ 3 * (d ^ 2 / 4) ^ 4 + 21 * poleBase m ^ 2 * (d ^ 2 / 4) ^ 5
          + 7 * poleBase m * (d ^ 2 / 4) ^ 6 + (d ^ 2 / 4) ^ 7)

theorem conv7 : ∀ m d : ℝ, 0 < m →
    Fpp 7 m * d ^ 2 ≤ poleBase (m + d) ^ 7 + poleBase (m - d) ^ 7 - 2 * poleBase m ^ 7 := by
  intro m d hm
  have hid : poleBase (m + d) ^ 7 + poleBase (m - d) ^ 7 - 2 * poleBase m ^ 7
      - Fpp 7 m * d ^ 2 = R7 m d := by
    unfold Fpp R7 poleBase
    ring
  rw [← sub_nonneg, hid]
  unfold R7
  have hP : 0 ≤ poleBase m := (poleBase_pos m).le
  have e0 : 0 ≤ d ^ 2 / 4 := by positivity
  have hu : 0 ≤ poleBase m + d ^ 2 / 4 := by linarith [sq_nonneg d]
  have hle : poleBase m ^ 5 ≤ (poleBase m + d ^ 2 / 4) ^ 5 :=
    pow_le_pow_left₀ hP (by linarith [sq_nonneg d]) 5
  have t1 := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 42)
      (sq_nonneg m)) e0) (sub_nonneg.mpr hle)
  have t4 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 70)
      (pow_nonneg hu 3)) (show 0 ≤ (m * d / 2) ^ 4 by positivity)
  have t6 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 14)
      (pow_nonneg hu 1)) (show 0 ≤ (m * d / 2) ^ 6 by positivity)
  have tlast : 0 ≤ 2 * (
          21 * poleBase m ^ 5 * (d ^ 2 / 4) ^ 2 + 35 * poleBase m ^ 4 * (d ^ 2 / 4) ^ 3
          + 35 * poleBase m ^ 3 * (d ^ 2 / 4) ^ 4 + 21 * poleBase m ^ 2 * (d ^ 2 / 4) ^ 5
          + 7 * poleBase m * (d ^ 2 / 4) ^ 6 + (d ^ 2 / 4) ^ 7) := by
    positivity
  linarith [t1, t4, t6, tlast]

theorem cell_bounds (i : ℕ) (hi : i < 32) :
    55 / 64 ≤ cellLo 32 i ∧ cellLo 32 i ≤ cellHi 32 i ∧ cellHi 32 i ≤ 56 / 64 := by
  unfold cellLo cellHi
  have hden : (0 : ℝ) < 64 * (32 : ℝ) := by positivity
  have h0 : (0 : ℝ) ≤ (i : ℝ) / (64 * (32 : ℝ)) := by positivity
  have h1 : ((i + 1 : ℕ) : ℝ) / (64 * (32 : ℝ)) ≤ 1 / 64 := by
    rw [div_le_iff₀ hden]
    norm_num
    exact_mod_cast (show i + 1 ≤ 32 from by omega)
  have h2 : (i : ℝ) / (64 * (32 : ℝ)) ≤ ((i + 1 : ℕ) : ℝ) / (64 * (32 : ℝ)) := by
    apply (div_le_div_iff_of_pos_right hden).2
    push_cast
    nlinarith
  exact ⟨by linarith, by linarith, by linarith⟩

/-- `B 7 L U > 1 / 10000` on each of the 32 closed cells. -/
theorem B7_cell (i : ℕ) (hi : i < 32) : 1 / 10000 < B 7 (cellLo 32 i) (cellHi 32 i) := by
  interval_cases i
  all_goals norm_num [B, Fp, Fpp, Pplus, T, crossBase, poleBase, cellLo, cellHi]

theorem delta_nonneg {x y : ℝ} (hx : x ∈ criticalInterval) (hy : y ∈ criticalInterval) :
    0 ≤ energyN 7 x y - energyN 7 (diagonalMap x y) (diagonalMap x y) := by
  obtain ⟨i, hi, hm⟩ := cell_cover (show (0 : ℕ) < 32 by norm_num) (mid_mem hx hy)
  have hb := cell_bounds i hi
  have h := delta_ge 7 (by norm_num) conv7 hb.1 hb.2.1 hb.2.2 hx hy hm
  have hw0 : 0 ≤ ((x - y) / 2) ^ 2 := sq_nonneg _
  have hpos : 0 ≤ ((x - y) / 2) ^ 2 * B 7 (cellLo 32 i) (cellHi 32 i) :=
    mul_nonneg hw0 (le_trans (by norm_num) (B7_cell i hi).le)
  linarith

theorem delta_pos {x y : ℝ} (hx : x ∈ criticalInterval) (hy : y ∈ criticalInterval)
    (hxy : x ≠ y) :
    0 < energyN 7 x y - energyN 7 (diagonalMap x y) (diagonalMap x y) := by
  obtain ⟨i, hi, hm⟩ := cell_cover (show (0 : ℕ) < 32 by norm_num) (mid_mem hx hy)
  have hb := cell_bounds i hi
  have h := delta_ge 7 (by norm_num) conv7 hb.1 hb.2.1 hb.2.2 hx hy hm
  have hw : 0 < ((x - y) / 2) ^ 2 := by
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)]
  have hpos : 0 < ((x - y) / 2) ^ 2 * B 7 (cellLo 32 i) (cellHi 32 i) :=
    mul_pos hw (lt_trans (by norm_num) (B7_cell i hi))
  linarith

/-- Weak sign on the closed critical square: `H_14 (z, z) ≤ H_14 (x, y)`. -/
theorem weak {x y : ℝ} (hx : x ∈ criticalInterval) (hy : y ∈ criticalInterval) :
    otherPairEnergy 14 (diagonalMap x y) (diagonalMap x y) ≤ otherPairEnergy 14 x y := by
  rw [otherPairEnergy_fourteen, otherPairEnergy_fourteen]
  linarith [delta_nonneg hx hy]

/-- Strict sign off the diagonal. -/
theorem strict {x y : ℝ} (hx : x ∈ criticalInterval) (hy : y ∈ criticalInterval)
    (hxy : x ≠ y) :
    otherPairEnergy 14 (diagonalMap x y) (diagonalMap x y) < otherPairEnergy 14 x y := by
  rw [otherPairEnergy_fourteen, otherPairEnergy_fourteen]
  linarith [delta_pos hx hy hxy]

end FivePointEnergy.Tasks.G4.Task_G4_7.H14
