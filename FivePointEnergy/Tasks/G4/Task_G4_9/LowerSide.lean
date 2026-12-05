module

public import FivePointEnergy.TaskStatements.Numerics.G4
import FivePointEnergy.Tasks.G4.Task_G4_1
import FivePointEnergy.Tasks.G4.Task_G4_9.LowerSide.UpperLeft
import FivePointEnergy.Tasks.G4.Task_G4_9.LowerSide.RightLower
import FivePointEnergy.Tasks.G4.Task_G4_9.LowerSide.RightMiddle
import FivePointEnergy.Tasks.G4.Task_G4_9.LowerSide.RightUpper
import FivePointEnergy.Tasks.G4.Task_G4_9.LowerSide.DiagonalLow
import FivePointEnergy.Tasks.G4.Task_G4_9.LowerSide.OffDiagonal
import FivePointEnergy.Tasks.G4.Task_G4_9.LowerSide.DiagonalHigh

/-! Certify the lower exterior of the critical square throughout the closed exponent interval. -/

namespace FivePointEnergy.Tasks.G4.Task_G4_9.LowerSide

open Set FivePointEnergy FivePointEnergy.Contracts
open FivePointEnergy.TaskStatements.G4 (theta)
open FivePointEnergy.TaskStatements.Numerics.G4 (BoxResults ClosedBox)
open Task_G4_4.UpperExponent.Certificate (Box)

public abbrev Statement : Prop := FivePointEnergy.TaskStatements.Numerics.G4.LowerSide

private theorem upperStrip (boxes : BoxResults) {s x y : ℝ}
    (hs : s ∈ Icc 15 sPlus) (hx : x ∈ Icc (43 / 64) (55 / 64))
    (hy : y ∈ Icc (55 / 64) 1) : 0 < theta s x y := by
  have hs' : 15 ≤ s ∧ s ≤ 7705 / 512 :=
    ⟨hs.1, hs.2.trans_eq (by norm_num [sPlus])⟩
  have ⟨hxlo, hxhi⟩ := hx
  have ⟨hylo, hyhi⟩ := hy
  by_cases h52 : x ≤ 52 / 64
  · apply Certificate.UpperLeft.verified boxes
    simp only [Certificate.boxUpperLeft, Box.real, ClosedBox.Contains, mem_Icc,
      Rat.cast_div, Rat.cast_ofNat]
    exact ⟨hs', ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  by_cases h58 : y ≤ 58 / 64
  · apply Certificate.RightLower.verified boxes
    simp only [Certificate.boxRightLower, Box.real, ClosedBox.Contains, mem_Icc,
      Rat.cast_div, Rat.cast_ofNat]
    exact ⟨hs', ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  by_cases h61 : y ≤ 61 / 64
  · apply Certificate.RightMiddle.verified boxes
    simp only [Certificate.boxRightMiddle, Box.real, ClosedBox.Contains, mem_Icc,
      Rat.cast_div, Rat.cast_ofNat]
    exact ⟨hs', ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · apply Certificate.RightUpper.verified boxes
    simp only [Certificate.boxRightUpper, Box.real, ClosedBox.Contains, mem_Icc,
      Rat.cast_div, Rat.cast_ofNat]
    exact ⟨hs', ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

private theorem lowerSquare (boxes : BoxResults) {s x y : ℝ}
    (hs : s ∈ Icc 15 sPlus) (hx : x ∈ Icc (43 / 64) (55 / 64))
    (hy : y ∈ Icc (43 / 64) (55 / 64)) : 0 < theta s x y := by
  have hs' : 15 ≤ s ∧ s ≤ 7705 / 512 :=
    ⟨hs.1, hs.2.trans_eq (by norm_num [sPlus])⟩
  have ⟨hxlo, hxhi⟩ := hx
  have ⟨hylo, hyhi⟩ := hy
  by_cases hX : x ≤ 49 / 64
  · by_cases hY : y ≤ 49 / 64
    · apply Certificate.DiagonalLow.verified boxes
      simp only [Certificate.boxDiagonalLow, Box.real, ClosedBox.Contains, mem_Icc,
        Rat.cast_div, Rat.cast_ofNat]
      exact ⟨hs', ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · have hspos : 0 < s := (by norm_num : (0 : ℝ) < 15).trans_le hs.1
      have hxpos : 0 < x := (by norm_num : (0 : ℝ) < 43 / 64).trans_le hxlo
      have hypos : 0 < y := (by norm_num : (0 : ℝ) < 43 / 64).trans_le hylo
      rw [theta, Task_G4_1.axisEnergy_symm s x y hspos hxpos hypos, ← theta]
      apply Certificate.OffDiagonal.verified boxes
      simp only [Certificate.boxOffDiagonal, Box.real, ClosedBox.Contains, mem_Icc,
        Rat.cast_div, Rat.cast_ofNat]
      exact ⟨hs', ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · by_cases hY : y ≤ 49 / 64
    · apply Certificate.OffDiagonal.verified boxes
      simp only [Certificate.boxOffDiagonal, Box.real, ClosedBox.Contains, mem_Icc,
        Rat.cast_div, Rat.cast_ofNat]
      exact ⟨hs', ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · apply Certificate.DiagonalHigh.verified boxes
      simp only [Certificate.boxDiagonalHigh, Box.real, ClosedBox.Contains, mem_Icc,
        Rat.cast_div, Rat.cast_ofNat]
      exact ⟨hs', ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

public theorem proof : Statement := by
  intro boxes exponent15 s hs x hx y hy hxout
  by_cases h : s = 15
  · subst s
    exact exponent15 x hx y hy
  have hx' : x ∈ Icc (43 / 64) (55 / 64) := ⟨hx.1, hxout.le⟩
  by_cases hy' : y ≤ 55 / 64
  · exact lowerSquare boxes hs hx' ⟨hy.1, hy'⟩
  · exact upperStrip boxes hs hx' ⟨le_of_not_ge hy', hy.2⟩

end FivePointEnergy.Tasks.G4.Task_G4_9.LowerSide
