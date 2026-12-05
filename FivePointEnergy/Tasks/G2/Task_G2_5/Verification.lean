import FivePointEnergy.Tasks.G2.Task_G2_5.Conditional
import Verification.AxiomAudit

/-! GitHub acceptance for the G2-5 conditional delivery and its first milestone. -/

namespace FivePointEnergy.Tasks.G2.Task_G2_5

open FivePointEnergy.Contracts FivePointEnergy.TaskStatements.G2

#check (Conditional.proof_of_inputs : G2_2 → G2_3 → TumanovMinimum → G2_5)
#check (Conditional.localStrict_g4 : G2_2 → G2_3 → LocalStrict .g4)

#audit_axioms Conditional.proof_of_inputs Conditional.localStrict_g4

end FivePointEnergy.Tasks.G2.Task_G2_5
