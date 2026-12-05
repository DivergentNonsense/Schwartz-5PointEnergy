module

public import FivePointEnergy.Tasks.G4.Task_G4_4.LowerExponent.Layout
import FivePointEnergy.Tasks.G4.Task_G4_4.LowerExponent.Tile0
import FivePointEnergy.Tasks.G4.Task_G4_4.LowerExponent.Tile1
import FivePointEnergy.Tasks.G4.Task_G4_4.LowerExponent.Tile2
import FivePointEnergy.Tasks.G4.Task_G4_4.LowerExponent.Tile3
import FivePointEnergy.Tasks.G4.Task_G4_4.LowerExponent.Tile4
import FivePointEnergy.Tasks.G4.Task_G4_4.LowerExponent.Tile5
import FivePointEnergy.Tasks.G4.Task_G4_4.LowerExponent.Tile6
import FivePointEnergy.Tasks.G4.Task_G4_4.LowerExponent.Tile7
import FivePointEnergy.Tasks.G4.Task_G4_4.LowerExponent.Tile8
import FivePointEnergy.Tasks.G4.Task_G4_4.LowerExponent.Tile9
import Mathlib.Tactic.FinCases

/-! Generated dispatch for the directly certified tiles. -/

namespace FivePointEnergy.Tasks.G4.Task_G4_4.LowerExponent.Certificate

open FivePointEnergy.Tasks.G4.Task_G4_4.UpperExponent.Certificate (PositiveOn)

public theorem numeric_positive (i : Fin 10) : PositiveOn (numericBox i) := by
  fin_cases i
  · exact Tile0.verified
  · exact Tile1.verified
  · exact Tile2.verified
  · exact Tile3.verified
  · exact Tile4.verified
  · exact Tile5.verified
  · exact Tile6.verified
  · exact Tile7.verified
  · exact Tile8.verified
  · exact Tile9.verified

end FivePointEnergy.Tasks.G4.Task_G4_4.LowerExponent.Certificate
