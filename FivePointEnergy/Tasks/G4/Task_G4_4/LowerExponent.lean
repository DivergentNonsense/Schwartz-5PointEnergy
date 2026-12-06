module

public import FivePointEnergy.TaskStatements.Numerics.G4
import FivePointEnergy.Tasks.G4.Task_G4_4.LowerExponent.Data
import Mathlib.Tactic.NormNum

/-! Critical II on the lower exponent interval. -/

namespace FivePointEnergy.Tasks.G4.Task_G4_4.LowerExponent

open FivePointEnergy.TaskStatements.Numerics.G4 (ClosedBox)

public abbrev Statement : Prop := FivePointEnergy.TaskStatements.Numerics.G4.LowerExponent

public theorem proof : Statement := by
  intro boxes s hs x hx y hy
  apply LowerExponent.Data.checked boxes s x y
  convert And.intro hs (And.intro hx hy) using 1
  norm_num [LowerExponent.Data.root, UpperExponent.Certificate.Box.real, ClosedBox.Contains, broadInterval]

end FivePointEnergy.Tasks.G4.Task_G4_4.LowerExponent
