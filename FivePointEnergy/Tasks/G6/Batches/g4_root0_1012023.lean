module

public import FivePointEnergy.Tasks.G6.Batch
import FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.Replay

/-! Strict comparison for the complete retained root 1012023, using the
fourth-power pair interval and tangent checker introduced for root 0022020. -/

@[expose] public section
namespace FivePointEnergy.Tasks.G6.Batches.g4_root0_1012023

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020 (replay_sound)

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def rootPath : List (Fin 4) := [1, 0, 1, 2, 0, 2, 3]

def shardRoot : Block := (preliminaryPartition.leafBlock initial rootPath).getD initial

theorem leaf_decoded : preliminaryPartition.leafBlock initial rootPath = some shardRoot := rfl

def subBox (path : List (Fin 4 × Fin 4)) : Block :=
  path.foldl (fun b step =>
    if step.1 = 0 then xChild b (step.2 == 1) else
      xyChild b step.1 (step.2 == 1 || step.2 == 2) (step.2 == 2 || step.2 == 3)) shardRoot

private theorem part0 : StrictOnBlock .g4 (subBox [(3, 0), (1, 0)]) :=
  replay_sound _ 1 [0x7] (by decide +kernel)

private theorem part1 : StrictOnBlock .g4 (subBox [(3, 0), (1, 1)]) :=
  replay_sound _ 1 [0x7] (by decide +kernel)

private theorem part2 : StrictOnBlock .g4 (subBox [(3, 0), (1, 2)]) :=
  replay_sound _ 49 [0x9235990990525220, 0x9399993552999999, 0x9999399999902999, 0x9] (by decide +kernel)

private theorem part3 : StrictOnBlock .g4 (subBox [(3, 0), (1, 3)]) :=
  replay_sound _ 41 [0x9999359990525220, 0x9929999399993552, 0x999993999] (by decide +kernel)

private theorem part4 : StrictOnBlock .g4 (subBox [(3, 1)]) :=
  replay_sound _ 19 [0x9999999952761230, 0x999] (by decide +kernel)

private theorem part5 : StrictOnBlock .g4 (subBox [(3, 2)]) :=
  replay_sound _ 1 [0x7] (by decide +kernel)

private theorem part6 : StrictOnBlock .g4 (subBox [(3, 3)]) :=
  replay_sound _ 1 [0x7] (by decide +kernel)

theorem rootComparison : StrictOnBlock .g4 shardRoot :=
  (Task_G6_4.strictOnBlock_of_quarter (b := subBox []) 3 (Task_G6_4.strictOnBlock_of_quarter (b := subBox [(3, 0)]) 1 part0 part1 part2 part3) part4 part5 part6)


theorem proof : BatchComparison .g4 initial [[1, 0, 1, 2, 0, 2, 3]] := by
  intro path hp
  have h : path = rootPath := List.mem_singleton.mp hp
  subst path
  exact ⟨shardRoot, leaf_decoded, rootComparison⟩

end FivePointEnergy.Tasks.G6.Batches.g4_root0_1012023
