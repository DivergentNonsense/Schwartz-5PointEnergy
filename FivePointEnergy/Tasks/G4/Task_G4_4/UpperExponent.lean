module

public import FivePointEnergy.TaskStatements.Numerics.G4
import FivePointEnergy.Tasks.G4.Task_G4_4.UpperExponent.Data
import Mathlib.Tactic.NormNum

/-! Critical II on the upper exponent interval. -/

namespace FivePointEnergy.Tasks.G4.Task_G4_4.UpperExponent

open FivePointEnergy.TaskStatements.Numerics.G4 (ClosedBox)

public abbrev Statement : Prop := FivePointEnergy.TaskStatements.Numerics.G4.UpperExponent

public theorem proof : Statement := by
  intro boxes s hs x hx y hy
  apply UpperExponent.Data.checked boxes s x y
  convert And.intro hs (And.intro hx hy) using 1
  norm_num [UpperExponent.Data.root, UpperExponent.Certificate.Box.real, ClosedBox.Contains, broadInterval]

end FivePointEnergy.Tasks.G4.Task_G4_4.UpperExponent
