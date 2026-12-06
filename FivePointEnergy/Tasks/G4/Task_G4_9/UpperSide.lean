module

public import FivePointEnergy.TaskStatements.Numerics.G4
import FivePointEnergy.Tasks.G4.Task_G4_1
import FivePointEnergy.Tasks.G4.Task_G4_9.UpperSide.Data

/-! Certify the part above x = 56/64 throughout the closed exponent interval. -/

namespace FivePointEnergy.Tasks.G4.Task_G4_9.UpperSide

open Set FivePointEnergy FivePointEnergy.Contracts
open FivePointEnergy.TaskStatements.G4 (theta)
open FivePointEnergy.TaskStatements.Numerics.G4 (BoxResults ClosedBox)
open Task_G4_4.UpperExponent.Certificate (Box)

public abbrev Statement : Prop := FivePointEnergy.TaskStatements.Numerics.G4.UpperSide

private theorem lowerStrip (boxes : BoxResults) {s x y : ℝ}
    (hs : s ∈ Icc 15 sPlus) (hx : x ∈ Icc (56 / 64) 1)
    (hy : y ∈ Icc (43 / 64) (56 / 64)) : 0 < theta s x y := by
  have hs' : 15 ≤ s ∧ s ≤ 7705 / 512 := by
    exact ⟨hs.1, hs.2.trans_eq (by norm_num [sPlus])⟩
  have ⟨hxlo, hxhi⟩ := hx
  have ⟨hylo, hyhi⟩ := hy
  by_cases h51 : y ≤ 51 / 64
  · apply Certificate.SecantData.checkedBottom boxes
    simp only [Certificate.boxBottom, Box.real, ClosedBox.Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat]
    exact ⟨hs', ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  by_cases h61 : x ≤ 61 / 64
  · apply Certificate.SecantData.checkedLowerLeft boxes
    simp only [Certificate.boxLowerLeft, Box.real, ClosedBox.Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat]
    exact ⟨hs', ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  by_cases h54 : y ≤ 54 / 64
  · apply Certificate.SecantData.checkedLowerMiddle boxes
    simp only [Certificate.boxLowerMiddle, Box.real, ClosedBox.Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat]
    exact ⟨hs', ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  by_cases h63 : x ≤ 63 / 64
  · apply Certificate.SecantData.checkedLowerRight boxes
    simp only [Certificate.boxLowerRight, Box.real, ClosedBox.Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat]
    exact ⟨hs', ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  by_cases h55 : y ≤ 55 / 64
  · apply Certificate.SecantData.checkedBottomTip boxes
    simp only [Certificate.boxBottomTip, Box.real, ClosedBox.Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat]
    exact ⟨hs', ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · apply Certificate.SecantData.checkedTopTip boxes
    simp only [Certificate.boxTopTip, Box.real, ClosedBox.Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat]
    exact ⟨hs', ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

private theorem upperSquare (boxes : BoxResults) {s x y : ℝ}
    (hs : s ∈ Icc 15 sPlus) (hx : x ∈ Icc (56 / 64) 1)
    (hy : y ∈ Icc (56 / 64) 1) : 0 < theta s x y := by
  have hs' : 15 ≤ s ∧ s ≤ 7705 / 512 := by
    exact ⟨hs.1, hs.2.trans_eq (by norm_num [sPlus])⟩
  have ⟨hxlo, hxhi⟩ := hx
  have ⟨hylo, hyhi⟩ := hy
  by_cases hX : x ≤ 60 / 64
  · by_cases hY : y ≤ 60 / 64
    · apply Certificate.SecantData.checkedDiagonalLow boxes
      simp only [Certificate.boxDiagonalLow, Box.real, ClosedBox.Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat]
      exact ⟨hs', ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · have hspos : 0 < s := (by norm_num : (0 : ℝ) < 15).trans_le hs.1
      have hxpos : 0 < x := (by norm_num : (0 : ℝ) < 56 / 64).trans_le hxlo
      have hypos : 0 < y := (by norm_num : (0 : ℝ) < 56 / 64).trans_le hylo
      rw [theta, Task_G4_1.axisEnergy_symm s x y hspos hxpos hypos, ← theta]
      apply Certificate.SecantData.checkedOffDiagonal boxes
      simp only [Certificate.boxOffDiagonal, Box.real, ClosedBox.Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat]
      exact ⟨hs', ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · by_cases hY : y ≤ 60 / 64
    · apply Certificate.SecantData.checkedOffDiagonal boxes
      simp only [Certificate.boxOffDiagonal, Box.real, ClosedBox.Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat]
      exact ⟨hs', ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · apply Certificate.SecantData.checkedDiagonalHigh boxes
      simp only [Certificate.boxDiagonalHigh, Box.real, ClosedBox.Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat]
      exact ⟨hs', ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

public theorem proof : Statement := by
  intro boxes exponent15 s hs x hx y hy hxout
  by_cases h : s = 15
  · subst s
    exact exponent15 x hx y hy
  have hx' : x ∈ Icc (56 / 64) 1 := ⟨hxout.le, hx.2⟩
  by_cases hy' : y ≤ 56 / 64
  · exact lowerStrip boxes hs hx' ⟨hy.1, hy'⟩
  · exact upperSquare boxes hs hx' ⟨le_of_not_ge hy', hy.2⟩

end FivePointEnergy.Tasks.G4.Task_G4_9.UpperSide
