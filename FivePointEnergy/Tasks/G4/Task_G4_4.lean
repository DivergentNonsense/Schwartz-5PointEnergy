module

public import FivePointEnergy.TaskStatements.Numerics.G4
import FivePointEnergy.Tasks.G4.Task_G4_1
import FivePointEnergy.Tasks.G4.Task_G4_3
import FivePointEnergy.Tasks.G4.Task_G4_8
import FivePointEnergy.Tasks.G4.Task_G4_4.BoxSoundness
import FivePointEnergy.Tasks.G4.Task_G4_4.LowerExponent
import FivePointEnergy.Tasks.G4.Task_G4_4.MiddleExponent
import FivePointEnergy.Tasks.G4.Task_G4_4.UpperExponent

/-! Critical II on the closed lower exponent range of Theorem 3.9. -/

namespace FivePointEnergy.Tasks.G4.Task_G4_4

open FivePointEnergy.TaskStatements.Numerics.G4

public theorem boxes : BoxResults :=
  BoxSoundness.proof Task_G4_1.proof Task_G4_3.proof Task_G4_8.proof

public theorem proof : FivePointEnergy.TaskStatements.G4.G4_4 :=
  g4_4_of_slices boxes LowerExponent.proof MiddleExponent.proof UpperExponent.proof

end FivePointEnergy.Tasks.G4.Task_G4_4
