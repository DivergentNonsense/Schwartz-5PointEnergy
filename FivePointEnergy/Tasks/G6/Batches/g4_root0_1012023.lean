module

public import FivePointEnergy.Tasks.G6.PairBatches.PairReplay

/-! Strict comparison for the complete retained root 1012023, using the
common pair intervals and one packed tree for the quartic, sextic and sharp potentials. -/

@[expose] public section
namespace FivePointEnergy.Tasks.G6.Batches.g4_root0_1012023

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open FivePointEnergy.Tasks.G6.PairBatches.PairReplay (SharedComparison replay_sound shared_quarter)

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def rootPath : List (Fin 4) := [1, 0, 1, 2, 0, 2, 3]

def shardRoot : Block := (preliminaryPartition.leafBlock initial rootPath).getD initial

theorem leaf_decoded : preliminaryPartition.leafBlock initial rootPath = some shardRoot := rfl

def subBox (path : List (Fin 4 × Fin 4)) : Block := PairBatches.PairReplay.subBox shardRoot path

def potentials : List PotentialId := [.g4, .g6, .g10Sharp]

private theorem part0 : SharedComparison potentials (subBox [(3, 0), (1, 0)]) :=
  replay_sound potentials _ 1 [0x7] (by decide +kernel)

private theorem part1 : SharedComparison potentials (subBox [(3, 0), (1, 1)]) :=
  replay_sound potentials _ 1 [0x7] (by decide +kernel)

private theorem part2 : SharedComparison potentials (subBox [(3, 0), (1, 2)]) :=
  replay_sound potentials _ 49 [0x9235990990525220, 0x9399993552999999, 0x9999399999902999, 0x9] (by decide +kernel)

private theorem part3 : SharedComparison potentials (subBox [(3, 0), (1, 3)]) :=
  replay_sound potentials _ 41 [0x9999359990525220, 0x9929999399993552, 0x999993999] (by decide +kernel)

private theorem part4 : SharedComparison potentials (subBox [(3, 1)]) :=
  replay_sound potentials _ 19 [0x9999999952761230, 0x999] (by decide +kernel)

private theorem part5 : SharedComparison potentials (subBox [(3, 2)]) :=
  replay_sound potentials _ 1 [0x7] (by decide +kernel)

private theorem part6 : SharedComparison potentials (subBox [(3, 3)]) :=
  replay_sound potentials _ 1 [0x7] (by decide +kernel)

theorem rootComparisons : SharedComparison potentials shardRoot :=
  (shared_quarter (b := subBox []) 3 (shared_quarter (b := subBox [(3, 0)]) 1 part0 part1 part2 part3) part4 part5 part6)


theorem rootComparison : StrictOnBlock .g4 shardRoot :=
  rootComparisons .g4 (by simp [potentials])

theorem comparison (p : PotentialId) (hp : p ∈ potentials) :
    BatchComparison p initial [[1, 0, 1, 2, 0, 2, 3]] := by
  intro path hpath
  have h : path = rootPath := List.mem_singleton.mp hpath
  subst path
  exact ⟨shardRoot, leaf_decoded, rootComparisons p hp⟩

theorem proof : BatchComparison .g4 initial [[1, 0, 1, 2, 0, 2, 3]] :=
  comparison .g4 (by simp [potentials])

end FivePointEnergy.Tasks.G6.Batches.g4_root0_1012023
