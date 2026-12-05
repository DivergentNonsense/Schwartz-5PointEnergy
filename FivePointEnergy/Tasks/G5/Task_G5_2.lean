module

public import FivePointEnergy.Tasks.G5.Task_G5_2.DirectedReplacement
public import FivePointEnergy.Tasks.G5.Task_G5_4

@[expose] public section

namespace FivePointEnergy.Tasks.G5.Task_G5_2

open FivePointEnergy.TaskStatements.G5

/-- The directed replacement bound, given G5-1's convex-hull approximation. -/
theorem proof (hHull : G5_1) : G5_2 :=
  DirectedReplacement.proof hHull Task_G5_4.proof

end FivePointEnergy.Tasks.G5.Task_G5_2
