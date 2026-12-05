module

public import FivePointEnergy.Tasks.G1.Task_G1_N.PointwiseLower
import FivePointEnergy.Tasks.G1.Task_G1_10

/-! G1-N conditional assembly. The analytic certificate is unconditional;
`TumanovMinimum` supplies the remaining quadratic-energy comparison. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G1.Task_G1_N

open FivePointEnergy.Contracts FivePointEnergy.TaskStatements.G1

/-- Negative-exponent interpolation, conditional only on G1-10. -/
theorem proof : TumanovMinimum → G1_N := PointwiseLower.proof_of_tumanov

/-- Negative-exponent interpolation with the closed biquadratic minimum. -/
theorem closedProof : G1_N :=
  proof Task_G1_10.proof

end FivePointEnergy.Tasks.G1.Task_G1_N
