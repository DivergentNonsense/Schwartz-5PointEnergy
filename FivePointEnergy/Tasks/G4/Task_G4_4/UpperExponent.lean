module

public import FivePointEnergy.TaskStatements.Numerics.G4
import FivePointEnergy.Tasks.G4.Task_G4_4.UpperExponent.LowerLeft
import FivePointEnergy.Tasks.G4.Task_G4_4.UpperExponent.UpperLeft
import FivePointEnergy.Tasks.G4.Task_G4_4.UpperExponent.LowerRight
import FivePointEnergy.Tasks.G4.Task_G4_4.UpperExponent.UpperRight
import Mathlib.Tactic.NormNum

/-! Critical II on the full broad square for exponents in `[59/4, 15]`. -/

namespace FivePointEnergy.Tasks.G4.Task_G4_4.UpperExponent

open FivePointEnergy.TaskStatements.Numerics.G4 (ClosedBox)

public abbrev Statement : Prop := FivePointEnergy.TaskStatements.Numerics.G4.UpperExponent

private theorem root_positive : Certificate.PositiveOn Certificate.root :=
  Certificate.PositiveOn.quarter Certificate.LowerLeft.verified Certificate.UpperLeft.verified
    Certificate.LowerRight.verified Certificate.UpperRight.verified

public theorem proof : Statement := by
  intro boxes s hs x hx y hy
  apply root_positive boxes s x y
  convert And.intro hs (And.intro hx hy) using 1
  norm_num [Certificate.root, Certificate.Box.real, ClosedBox.Contains, broadInterval]

end FivePointEnergy.Tasks.G4.Task_G4_4.UpperExponent
