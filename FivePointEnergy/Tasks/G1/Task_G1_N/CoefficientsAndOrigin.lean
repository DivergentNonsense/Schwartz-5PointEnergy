module

public import FivePointEnergy.TaskStatements.Numerics.G1

/-! Negative-exponent interpolation coefficients and origin value. -/

namespace FivePointEnergy.Tasks.G1.Task_G1_N.CoefficientsAndOrigin

public abbrev Statement : Prop :=
  FivePointEnergy.TaskStatements.Numerics.G1.CoefficientsAndOrigin

/-
Use the four matrix rows for the coefficients and the polynomial evaluation at 4.
Verify the endpoint estimates and the closed middle cover with the shared C-2 bounds.

public theorem proof : Statement := by
-/

end FivePointEnergy.Tasks.G1.Task_G1_N.CoefficientsAndOrigin
