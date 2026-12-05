module

public import FivePointEnergy.TaskStatements.G4
import FivePointEnergy.Tasks.G4.Task_G4_1
import FivePointEnergy.Tasks.G4.Task_G4_4
import FivePointEnergy.Tasks.G4.Task_G4_9.LowerSide
import FivePointEnergy.Tasks.G4.Task_G4_9.UpperSide

/-! Both exponent ranges of Critical II (Theorem 3.9). -/

namespace FivePointEnergy.Tasks.G4.Task_G4_9

public theorem proof : FivePointEnergy.TaskStatements.G4.G4_9 :=
  FivePointEnergy.TaskStatements.Numerics.G4.g4_9_of_sides Task_G4_1.proof
    Task_G4_4.boxes Task_G4_4.proof LowerSide.proof UpperSide.proof

end FivePointEnergy.Tasks.G4.Task_G4_9
