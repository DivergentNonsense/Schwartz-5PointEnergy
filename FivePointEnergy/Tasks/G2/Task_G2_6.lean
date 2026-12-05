module

public import FivePointEnergy.TaskStatements.G2
public import FivePointEnergy.Tasks.G2.Task_G2_6.Powers123
public import FivePointEnergy.Tasks.G2.Task_G2_6.Powers456
public import FivePointEnergy.Tasks.G2.Task_G2_6.Power10
public import FivePointEnergy.Tasks.G2.Task_G2_6.Energy

/-! # G2-6: seventh-derivative certificates and the whole-energy remainder (Schwartz v4, §5.5)

Delivery for `FivePointEnergy.Tasks.G2.Task_G2_6.proof`, target path
`FivePointEnergy/Tasks/G2/Task_G2_6.lean`.

* `pairs`: the scopes `Powers123`, `Powers456` and `Power10`, joined by `pairs_of_scopes`.
* `energy`: `Energy.energy_of_pairs`, with four terms per coordinate and the scaled bounds of
  the seven base powers.
-/

@[expose] public section

namespace FivePointEnergy.Tasks.G2.Task_G2_6

open FivePointEnergy.TaskStatements.Numerics.G2

/-- G2-6: Lemma 5.6 with the seven base-power certificates and the whole-energy bound. -/
theorem proof : FivePointEnergy.TaskStatements.G2.G2_6 :=
  have hpairs := pairs_of_scopes Powers123.proof Powers456.proof Power10.proof
  ⟨hpairs, Energy.energy_of_pairs hpairs⟩

end FivePointEnergy.Tasks.G2.Task_G2_6
