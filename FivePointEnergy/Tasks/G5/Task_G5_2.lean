module

public import FivePointEnergy.Tasks.G5.Task_G5_2.DirectedReplacement
public import FivePointEnergy.Tasks.G5.Task_G5_4
import FivePointEnergy.Tasks.G5.Task_G5_1

@[expose] public section

namespace FivePointEnergy.Tasks.G5.Task_G5_2

open FivePointEnergy.TaskStatements.G5

/-- The directed replacement bound, given G5-1's convex-hull approximation. -/
theorem proof (hHull : G5_1) : G5_2 :=
  DirectedReplacement.proof hHull Task_G5_4.proof

/-- The directed replacement bound for every admissible component. -/
theorem closedProof : G5_2 :=
  proof Task_G5_1.proof

end FivePointEnergy.Tasks.G5.Task_G5_2
