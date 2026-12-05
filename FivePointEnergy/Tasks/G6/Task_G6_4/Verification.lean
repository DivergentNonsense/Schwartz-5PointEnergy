import FivePointEnergy.Tasks.G6.Task_G6_4.Closure
import Verification.AxiomAudit

/-! GitHub acceptance for the two closed replay guarantees of G6-4. -/

namespace FivePointEnergy.Tasks.G6.Task_G6_4

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

#check (replaySound :
  ∀ leaf : EnergyLeafImplementation, PackedReplaySound (checkPacked leaf.check))

#check (@strictOnBlock_of_replay :
  ∀ {p : PotentialId} {b : Block}, PackedShardReplay p b → StrictOnBlock p b)

#audit_axioms replaySound strictOnBlock_of_replay

end FivePointEnergy.Tasks.G6.Task_G6_4
