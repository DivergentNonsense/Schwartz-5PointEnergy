import FivePointEnergy.Tasks.G6.WeightedGram
import FivePointEnergy.Tasks.G6.PairBatches.QuarticBelow
import Verification.AxiomAudit

open FivePointEnergy FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open FivePointEnergy.Tasks.G6 FivePointEnergy.Tasks.G6.PairBatches

private def root : Block :=
  (preliminaryPartition.leafBlock initial [1, 1, 0, 3, 1, 2, 3]).getD initial

/-- Closed subtree of PR #187, with 28 terminal boxes in the original certificate. -/
private def sample : Block := QuarticBelow.subBox root
  [(1,3), (3,0), (1,3), (3,0), (3,0), (3,1), (2,0), (3,3), (2,1), (0,0), (1,3)]

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

private theorem comparison : StrictOnBlock .g4 sample :=
  WeightedGram.sound .g4 (w := ![21/16, 59/16, 47/16, 27/8, 11/8]) (by decide +kernel)

#audit_axioms comparison
