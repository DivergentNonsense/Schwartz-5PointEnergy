module

public import FivePointEnergy.Tasks.G1.Task_G1_10.Special

@[expose] public section

namespace FivePointEnergy.Tasks.G1.Task_G1_10

/-- Every labelled five-point tuple satisfies the biquadratic minimum and congruence equality. -/
theorem proof : FivePointEnergy.TaskStatements.G1.G1_10 :=
  Assembly.assemble Task_G1_8.proof Special.classify

end FivePointEnergy.Tasks.G1.Task_G1_10
