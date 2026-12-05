module

public import FivePointEnergy.TaskStatements.G2
import FivePointEnergy.Tasks.G2.Task_G2_3.Numeric
import FivePointEnergy.Tasks.G2.Task_G2_3.TaylorSoundness

/-! # G2-3: centre derivatives of orders three through six (Schwartz v4, §5.4)

Sort the coordinate words by symmetry and project them onto each point pair. The local
derivatives are Taylor coefficients multiplied by the product of the coordinate factorials.
The kernel checks the degree-six point-pair tables and all four orders of rational bounds
for each of the four potentials, including the signed combination for `g5Flat`.
-/

namespace FivePointEnergy.Tasks.G2.Task_G2_3

/-- The centre derivative bounds in Lemma 5.5, with the specified Taylor scaling. -/
public theorem proof : FivePointEnergy.TaskStatements.G2.G2_3 :=
  proof_of_verify taylorEnergyQ_eq third_checked higher_checked

end FivePointEnergy.Tasks.G2.Task_G2_3
