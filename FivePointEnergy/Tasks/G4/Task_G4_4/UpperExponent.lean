module

public import FivePointEnergy.TaskStatements.Numerics.G4
import FivePointEnergy.Tasks.G4.Task_G4_4.UpperExponent.LowerLeft
import FivePointEnergy.Tasks.G4.Task_G4_4.UpperExponent.LowerRight
import FivePointEnergy.Tasks.G4.Task_G4_4.UpperExponent.UpperRight
import FivePointEnergy.Tasks.G4.Task_G4_1
import Mathlib.Tactic.NormNum

/-! Critical II on the full broad square for exponents in `[59/4, 15]`. -/

namespace FivePointEnergy.Tasks.G4.Task_G4_4.UpperExponent

open FivePointEnergy.TaskStatements.G4 (theta)
open FivePointEnergy.TaskStatements.Numerics.G4 (ClosedBox)

public abbrev Statement : Prop := FivePointEnergy.TaskStatements.Numerics.G4.UpperExponent

private theorem upperLeft_positive : Certificate.PositiveOn (Certificate.root.quarter false true) := by
  intro boxes s x y h
  have hswap : (Certificate.root.quarter true false).real.Contains s y x :=
    ⟨h.1, h.2.2, h.2.1⟩
  have hs : 0 < s := lt_of_lt_of_le (by
    norm_num [Certificate.root, Certificate.Box.quarter, Certificate.Box.real]) h.1.1
  have hx : 0 < x := lt_of_lt_of_le (by
    norm_num [Certificate.root, Certificate.Box.quarter, Certificate.Box.real]) h.2.1.1
  have hy : 0 < y := lt_of_lt_of_le (by
    norm_num [Certificate.root, Certificate.Box.quarter, Certificate.Box.real]) h.2.2.1
  rw [theta, Task_G4_1.axisEnergy_symm s x y hs hx hy, ← theta]
  exact Certificate.LowerRight.verified boxes s y x hswap

private theorem root_positive : Certificate.PositiveOn Certificate.root :=
  Certificate.PositiveOn.quarter Certificate.LowerLeft.verified upperLeft_positive
    Certificate.LowerRight.verified Certificate.UpperRight.verified

public theorem proof : Statement := by
  intro boxes s hs x hx y hy
  apply root_positive boxes s x y
  convert And.intro hs (And.intro hx hy) using 1
  norm_num [Certificate.root, Certificate.Box.real, ClosedBox.Contains, broadInterval]

end FivePointEnergy.Tasks.G4.Task_G4_4.UpperExponent
