import FivePointEnergy.Tasks.G6.Task_G6_10.CompetitionBox
import FivePointEnergy.Tasks.G6.Task_G6_4.Closure
import FivePointEnergy.Tasks.G6.PairTangent
import FivePointEnergy.Tasks.G6.AnalyticBatch
import Verification.AxiomAudit
open FivePointEnergy FivePointEnergy.G6 FivePointEnergy.Tasks.G6 FivePointEnergy.TaskStatements.G6

/-! Two small real replays on the adopted domains. -/

namespace RegionalSample

-- PR #166 has 128 terminal leaves under this single retained root.
private def outerPath : List (Fin 4) := [1,0,1,2,3,3,3]
private def outerBox := (preliminaryPartition.leafBlock initial outerPath).getD initial
example : preliminaryPartition.leafBlock initial outerPath = some outerBox := rfl

private theorem outer_proof : StrictOnBlock .g4 outerBox :=
  Regional.sound .g4 (by decide +kernel)
private theorem packed_proof : StrictOnBlock .g4 outerBox :=
  AnalyticBatch.checkPacked_sound .g4 _ 1 [10] (by decide +kernel)
#audit_axioms outer_proof packed_proof

-- An opposite-sign minor coordinate in a common outer band, and a B+ hemisphere root.
private theorem common_side_replay : StrictOnBlock .g5Flat
    ((preliminaryPartition.leafBlock initial [1,0,2,2,3,3,2]).getD initial) :=
  AnalyticBatch.checkPacked_sound .g5Flat _ 1 [10] (by decide +kernel)
private theorem hemisphere_replay : StrictOnBlock .g3
    ((preliminaryPartition.leafBlock initial [1,2,0,2,0,2,0]).getD initial) :=
  AnalyticBatch.checkPacked_sound .g3 _ 1 [10] (by decide +kernel)
#audit_axioms common_side_replay hemisphere_replay

example : Regional.check .g4
    ((preliminaryPartition.leafBlock initial [1,0,1,2,0,2,0]).getD initial) = false := by
  decide +kernel

end RegionalSample

namespace G4ClipSample
def path : List (Fin 4) := [1,1,1,2,2,3,3]
def box := (preliminaryPartition.leafBlock initial path).getD initial
example : preliminaryPartition.leafBlock initial path = some box := rfl
theorem proof : StrictOnBlock .g4 box := by
  apply PairTangent.strictOnBlock_of_below (c := 13/8)
  · intro q hx
    apply PairTangent.energy_g4_gt_of_x q
    norm_num at hx ⊢
    exact hx
  · apply AnalyticBatch.checkPacked_sound .g4 _ 13 [0x66666b6326661]
    decide +kernel
#audit_axioms proof
end G4ClipSample

namespace CompetitionAudit
open FivePointEnergy.Tasks.G6.Task_G6_10

def descend (b : Block) (step : Fin 4 × Fin 4) : Block :=
  if step.1 = 0 then xChild b (step.2 == 1)
  else xyChild b step.1 (step.2 == 1 || step.2 == 2) (step.2 == 2 || step.2 == 3)

def path : List (Fin 4 × Fin 4) :=
  [(3,0),(1,2),(2,1),(3,3),(1,1),(2,0),(0,1),(3,3),(1,1),(2,1),(0,0),(3,2),(1,0)]

def sampledBox : Block := path.foldl descend <| CompetitionBox.box (Coverage.shardRoot false true)

example : List.ofFn (fun i : Fin 4 =>
    let r := sampledBox i; [r.xlo,r.xhi,r.ylo,r.yhi]) =
    [[931/1024,1927/2048,0,0],[-115/4096,-115/8192,-813/1024,-6389/8192],
    [-1747/2048,-849/1024,0,49/2048],[115/8192,115/4096,6389/8192,813/1024]] := by decide +kernel

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
private theorem accepted : checkPacked Task_G6_3.energyLeafImplementation.check
    .g10SharpSharp sampledBox 1 [11] = true := by decide +kernel

theorem strict : StrictOnBlock .g10SharpSharp sampledBox :=
 Task_G6_4.replaySound Task_G6_3.energyLeafImplementation .g10SharpSharp sampledBox 1 [11] accepted

#audit_axioms strict
end CompetitionAudit
