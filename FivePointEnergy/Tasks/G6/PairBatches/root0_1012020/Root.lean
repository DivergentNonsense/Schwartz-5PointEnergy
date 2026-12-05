module

public import FivePointEnergy.Tasks.G6.PairBatches.PairReplay

@[expose] public section

namespace FivePointEnergy.Tasks.G6.PairBatches.root0_1012020

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

def rootPath : List (Fin 4) := [1, 0, 1, 2, 0, 2, 0]

def shardRoot : Block := (preliminaryPartition.leafBlock initial rootPath).getD initial

theorem leaf_decoded : preliminaryPartition.leafBlock initial rootPath = some shardRoot := rfl

def subBox (path : List (Fin 4 × Fin 4)) : Block := PairReplay.subBox shardRoot path

def potentials : List PotentialId := [.g3, .g4, .g5Flat, .g6, .g10Sharp]

inductive Member where
  | cubic | quartic | flatQuintic | sextic | sharp

def Member.potential : Member → PotentialId
  | .cubic => .g3
  | .quartic => .g4
  | .flatQuintic => .g5Flat
  | .sextic => .g6
  | .sharp => .g10Sharp

theorem Member.potential_mem (m : Member) : m.potential ∈ potentials := by
  cases m <;> simp [Member.potential, potentials]

end FivePointEnergy.Tasks.G6.PairBatches.root0_1012020
