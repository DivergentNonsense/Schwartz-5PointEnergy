import Lean.Data.Json
import FivePointEnergy.Tasks.G6.AnalyticBatch
import FivePointEnergy.Tasks.G6.CubicTail
import FivePointEnergy.Tasks.G6.Task_G6_10
import FivePointEnergy.Tasks.G6.Task_G6_10.CompetitionBox
import Verification.AxiomAudit

open Lean FivePointEnergy.G6
open FivePointEnergy.Tasks.G6.ReducedCoverage
open FivePointEnergy.Tasks.G6.Task_G6_10.Coverage (shardPath)

#audit_axioms
  FivePointEnergy.Tasks.G6.Task_G6_10.proof
  FivePointEnergy.Tasks.G6.Task_G6_10.energy_gt_14363
  FivePointEnergy.Tasks.G6.Regional.retained_of_remaining
  FivePointEnergy.Tasks.G6.Regional.sound
  FivePointEnergy.Tasks.G6.Regional.ordinaryUpper
  FivePointEnergy.Tasks.G6.Regional.fullDomain_of_two_blocks
  FivePointEnergy.Tasks.G6.AnalyticBatch.comparison_of_packed
  FivePointEnergy.Tasks.G6.Task_G6_10.CompetitionBox.comparison_of_packed
  FivePointEnergy.Tasks.G6.CubicTail.strictOnBlock_g3_extendedInitial
  FivePointEnergy.Tasks.G6.CubicTail.fullDomain_g3_of_ordinary_retained
  FivePointEnergy.Tasks.G6.ReducedCoverage.Region.covers
  FivePointEnergy.Tasks.G6.ReducedCoverage.retained_on_both_roots
  FivePointEnergy.Tasks.G6.ReducedCoverage.strictOnBlock_of_retained
  FivePointEnergy.Tasks.G6.ReducedCoverage.fullDomain_of_blocks
  FivePointEnergy.Tasks.G6.ReducedCoverage.fullDomain_of_retained
  FivePointEnergy.Tasks.G6.ReducedCoverage.calculation_of_retained
  FivePointEnergy.Tasks.G6.Task_G6_10.Coverage.fullDomain_of_four_shards

namespace ShardLayout

open FivePointEnergy.TaskStatements.G6 (PotentialId)

/-- The shared height certificate proves the comparison on every competition root. -/
example : FivePointEnergy.TaskStatements.G6.FullDomainComparison .g10SharpSharp :=
  FivePointEnergy.Tasks.G6.Task_G6_10.proof

def analyticCutoffs : Json := Json.mkObj <|
  ([("g3", .g3), ("g4", .g4), ("g5Flat", .g5Flat), ("g6", .g6),
    ("g10Sharp", .g10Sharp), ("g10SharpSharp", .g10SharpSharp)] : List (String × PotentialId)).filterMap
    fun (name, p) => (FivePointEnergy.Tasks.G6.AnalyticBatch.cutoff? p).map fun q =>
      (name, toJson (toString q))

def leafPaths : Partition → List (List (Fin 4))
  | .leaf => [[]]
  | .bisect left right =>
    (leafPaths left).map (0 :: ·) ++ (leafPaths right).map (1 :: ·)
  | .quarter _ sw se ne nw =>
    (leafPaths sw).map (0 :: ·) ++ (leafPaths se).map (1 :: ·) ++
      (leafPaths ne).map (2 :: ·) ++ (leafPaths nw).map (3 :: ·)

def endpoints (box : Block) : List (List String) :=
  (List.ofFn (fun i : Fin 4 => box i)).map fun r =>
    [toString r.xlo, toString r.xhi, toString r.ylo, toString r.yhi]

def pathKey (path : List (Fin 4)) : String :=
  String.ofList (path.map (fun k => Char.ofNat ('0'.toNat + k.val)))

def competitionBoxes : Json := Id.run do
  let mut boxes := []
  for a in [false, true] do
    for b in [false, true] do
      let root := FivePointEnergy.Tasks.G6.Task_G6_10.Coverage.shardRoot a b
      let tight := FivePointEnergy.Tasks.G6.Task_G6_10.CompetitionBox.box root
      boxes := (pathKey (shardPath a b), toJson (endpoints tight)) :: boxes
  return Json.mkObj boxes

/-- Numeric claim exclusions on root0, exported with the same checker as the coverage proof. -/
private theorem common_check (p : PotentialId) (b : Block) :
    FivePointEnergy.Tasks.G6.Regional.check p b = FivePointEnergy.Tasks.G6.Regional.check .g4 b := rfl

def analyticPaths (paths : List (List (Fin 4))) : Json := Id.run do
  let ordinary := paths.filter fun path =>
    Region.near.retains path || Region.ordinaryLower.retains path || Region.ordinaryUpper.retains path
  let covered := ordinary.filter fun path =>
    (preliminaryPartition.leafBlock initial path).any (FivePointEnergy.Tasks.G6.Regional.check .g4)
  let result := Json.mkObj [("root0", toJson (covered.map pathKey))]
  return Json.mkObj <| ["g3", "g4", "g5Flat", "g6", "g10Sharp"].map fun name => (name, result)

def rootLayout (box : Block) (paths : List (List (Fin 4))) : IO Json := do
  let mut leaves := #[]
  for path in paths do
    let some child := preliminaryPartition.leafBlock box path
      | throw (IO.userError "A preliminary leaf path could not be resolved.")
    leaves := leaves.push (toJson (pathKey path, endpoints child))
  pure <| Json.mkObj [("bounds", toJson (endpoints box)), ("leaves", .arr leaves)]

def retainedLayout (paths : List (List (Fin 4))) : Json :=
  let retained (r : Region) := toJson ((paths.filter r.retains).map pathKey)
  let competition := [shardPath false true, shardPath false false, shardPath true true, shardPath true false]
  Json.mkObj [("A", retained .near), ("B-", retained .ordinaryLower),
    ("B+", retained .ordinaryUpper), ("C-", retained .extendedLower),
    ("C+", retained .extendedUpper), ("competition", toJson (competition.map pathKey))]

end ShardLayout

def main (args : List String) : IO Unit := do
  unless args.isEmpty do
    throw (IO.userError "Use ShardLayout.lean with no arguments.")
  let paths := ShardLayout.leafPaths preliminaryPartition
  let root0 ← ShardLayout.rootLayout initial paths
  let root1 ← ShardLayout.rootLayout extendedInitial paths
  IO.println (Json.mkObj [
    ("roots", Json.mkObj [("root0", root0), ("root1", root1)]),
    ("analytic_cutoffs", ShardLayout.analyticCutoffs),
    ("analytic_paths", ShardLayout.analyticPaths paths),
    ("competition_boxes", ShardLayout.competitionBoxes),
    ("analytic_roots", Json.mkObj [("g3", toJson ["root1"])]),
    ("certified_roots", Json.mkObj [("g10SharpSharp", toJson ["root0"])]),
    ("retained_regions", ShardLayout.retainedLayout paths)]).compress
