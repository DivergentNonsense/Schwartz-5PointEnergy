module

public import FivePointEnergy.Tasks.G4.Task_G4_7.Common
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G4-7: the exponent-16 certificate (`n = 8`)

The convexity remainder of `poleBase ^ 8` is written as the explicit sum of nonnegative terms
`R8`, which discharges the hypothesis of the cell theorem `Common.delta_ge`, and
`B 8 L U > 1 / 500` on each of the 4 closed cells of the subdivision of `I`.
Hence `Δ H_16 ≥ 0` on `I × I`, strictly off the diagonal.
-/

@[expose] public section

noncomputable section

namespace FivePointEnergy.Tasks.G4.Task_G4_7.H16

open FivePointEnergy (criticalInterval)
open FivePointEnergy.TaskStatements.G4 (poleBase crossBase otherPairEnergy)
open FivePointEnergy.Contracts (diagonalMap)
open FivePointEnergy.Tasks.G4.Task_G4_1 (poleBase_pos)
open FivePointEnergy.Tasks.G4.Task_G4_7.Common

/-- The convexity remainder of `poleBase ^ 8` in mean/deviation coordinates: with
`e = d ^ 2 / 4` and `v = m * d / 2` one has `poleBase (m ± d) = poleBase m + e ± v`, and the
remainder `poleBase (m + d) ^ 8 + poleBase (m - d) ^ 8 - 2 poleBase m ^ 8 - Fpp 8 m d ^ 2`
equals `R8 m d`. -/
def R8 (m d : ℝ) : ℝ :=
  56 * m ^ 2 * (d ^ 2 / 4) * ((poleBase m + d ^ 2 / 4) ^ 6 - poleBase m ^ 6)
    + 140 * (poleBase m + d ^ 2 / 4) ^ 4 * (m * d / 2) ^ 4
    + 56 * (poleBase m + d ^ 2 / 4) ^ 2 * (m * d / 2) ^ 6
    + 2 * (m * d / 2) ^ 8
    + 2 * (28 * poleBase m ^ 6 * (d ^ 2 / 4) ^ 2 + 56 * poleBase m ^ 5 * (d ^ 2 / 4) ^ 3
          + 70 * poleBase m ^ 4 * (d ^ 2 / 4) ^ 4 + 56 * poleBase m ^ 3 * (d ^ 2 / 4) ^ 5
          + 28 * poleBase m ^ 2 * (d ^ 2 / 4) ^ 6 + 8 * poleBase m * (d ^ 2 / 4) ^ 7
          + (d ^ 2 / 4) ^ 8)

theorem conv8 : ∀ m d : ℝ, 0 < m →
    Fpp 8 m * d ^ 2 ≤ poleBase (m + d) ^ 8 + poleBase (m - d) ^ 8 - 2 * poleBase m ^ 8 := by
  intro m d hm
  have hid : poleBase (m + d) ^ 8 + poleBase (m - d) ^ 8 - 2 * poleBase m ^ 8
      - Fpp 8 m * d ^ 2 = R8 m d := by
    unfold Fpp R8 poleBase
    ring
  rw [← sub_nonneg, hid]
  unfold R8
  have hP : 0 ≤ poleBase m := (poleBase_pos m).le
  have e0 : 0 ≤ d ^ 2 / 4 := by positivity
  have hu : 0 ≤ poleBase m + d ^ 2 / 4 := by linarith [sq_nonneg d]
  have hle : poleBase m ^ 6 ≤ (poleBase m + d ^ 2 / 4) ^ 6 :=
    pow_le_pow_left₀ hP (by linarith [sq_nonneg d]) 6
  have t1 := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 56)
      (sq_nonneg m)) e0) (sub_nonneg.mpr hle)
  have t4 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 140)
      (pow_nonneg hu 4)) (show 0 ≤ (m * d / 2) ^ 4 by positivity)
  have t6 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 56)
      (pow_nonneg hu 2)) (show 0 ≤ (m * d / 2) ^ 6 by positivity)
  have t8 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (pow_nonneg hu 0)) (show 0 ≤ (m * d / 2) ^ 8 by positivity)
  have tlast : 0 ≤ 2 * (
          28 * poleBase m ^ 6 * (d ^ 2 / 4) ^ 2 + 56 * poleBase m ^ 5 * (d ^ 2 / 4) ^ 3
          + 70 * poleBase m ^ 4 * (d ^ 2 / 4) ^ 4 + 56 * poleBase m ^ 3 * (d ^ 2 / 4) ^ 5
          + 28 * poleBase m ^ 2 * (d ^ 2 / 4) ^ 6 + 8 * poleBase m * (d ^ 2 / 4) ^ 7
          + (d ^ 2 / 4) ^ 8) := by
    positivity
  linarith [t1, t4, t6, t8, tlast]

theorem cell_bounds (i : ℕ) (hi : i < 4) :
    55 / 64 ≤ cellLo 4 i ∧ cellLo 4 i ≤ cellHi 4 i ∧ cellHi 4 i ≤ 56 / 64 := by
  unfold cellLo cellHi
  have hden : (0 : ℝ) < 64 * (4 : ℝ) := by positivity
  have h0 : (0 : ℝ) ≤ (i : ℝ) / (64 * (4 : ℝ)) := by positivity
  have h1 : ((i + 1 : ℕ) : ℝ) / (64 * (4 : ℝ)) ≤ 1 / 64 := by
    rw [div_le_iff₀ hden]
    norm_num
    exact_mod_cast (show i + 1 ≤ 4 from by omega)
  have h2 : (i : ℝ) / (64 * (4 : ℝ)) ≤ ((i + 1 : ℕ) : ℝ) / (64 * (4 : ℝ)) := by
    apply (div_le_div_iff_of_pos_right hden).2
    push_cast
    nlinarith
  exact ⟨by linarith, by linarith, by linarith⟩

/-- `B 8 L U > 1 / 500` on each of the 4 closed cells. -/
theorem B8_cell (i : ℕ) (hi : i < 4) : 1 / 500 < B 8 (cellLo 4 i) (cellHi 4 i) := by
  interval_cases i
  all_goals norm_num [B, Fp, Fpp, Pplus, T, crossBase, poleBase, cellLo, cellHi]

theorem delta_nonneg {x y : ℝ} (hx : x ∈ criticalInterval) (hy : y ∈ criticalInterval) :
    0 ≤ energyN 8 x y - energyN 8 (diagonalMap x y) (diagonalMap x y) := by
  obtain ⟨i, hi, hm⟩ := cell_cover (show (0 : ℕ) < 4 by norm_num) (mid_mem hx hy)
  have hb := cell_bounds i hi
  have h := delta_ge 8 (by norm_num) conv8 hb.1 hb.2.1 hb.2.2 hx hy hm
  have hw0 : 0 ≤ ((x - y) / 2) ^ 2 := sq_nonneg _
  have hpos : 0 ≤ ((x - y) / 2) ^ 2 * B 8 (cellLo 4 i) (cellHi 4 i) :=
    mul_nonneg hw0 (le_trans (by norm_num) (B8_cell i hi).le)
  linarith

theorem delta_pos {x y : ℝ} (hx : x ∈ criticalInterval) (hy : y ∈ criticalInterval)
    (hxy : x ≠ y) :
    0 < energyN 8 x y - energyN 8 (diagonalMap x y) (diagonalMap x y) := by
  obtain ⟨i, hi, hm⟩ := cell_cover (show (0 : ℕ) < 4 by norm_num) (mid_mem hx hy)
  have hb := cell_bounds i hi
  have h := delta_ge 8 (by norm_num) conv8 hb.1 hb.2.1 hb.2.2 hx hy hm
  have hw : 0 < ((x - y) / 2) ^ 2 := by
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)]
  have hpos : 0 < ((x - y) / 2) ^ 2 * B 8 (cellLo 4 i) (cellHi 4 i) :=
    mul_pos hw (lt_trans (by norm_num) (B8_cell i hi))
  linarith

/-- Weak sign on the closed critical square: `H_16 (z, z) ≤ H_16 (x, y)`. -/
theorem weak {x y : ℝ} (hx : x ∈ criticalInterval) (hy : y ∈ criticalInterval) :
    otherPairEnergy 16 (diagonalMap x y) (diagonalMap x y) ≤ otherPairEnergy 16 x y := by
  rw [otherPairEnergy_sixteen, otherPairEnergy_sixteen]
  linarith [delta_nonneg hx hy]

/-- Strict sign off the diagonal. -/
theorem strict {x y : ℝ} (hx : x ∈ criticalInterval) (hy : y ∈ criticalInterval)
    (hxy : x ≠ y) :
    otherPairEnergy 16 (diagonalMap x y) (diagonalMap x y) < otherPairEnergy 16 x y := by
  rw [otherPairEnergy_sixteen, otherPairEnergy_sixteen]
  linarith [delta_pos hx hy hxy]

end FivePointEnergy.Tasks.G4.Task_G4_7.H16
