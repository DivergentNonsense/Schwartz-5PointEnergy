import Lean.Data.Json
import FivePointEnergy.Tasks.G6.ReducedCoverage
import FivePointEnergy.Tasks.G6.Task_G6_10.Coverage
import Verification.AxiomAudit

open Lean FivePointEnergy.G6
open FivePointEnergy.Tasks.G6.ReducedCoverage
open FivePointEnergy.Tasks.G6.Task_G6_10.Coverage (shardPath)

#audit_axioms
  FivePointEnergy.Tasks.G6.ReducedCoverage.Region.covers
  FivePointEnergy.Tasks.G6.ReducedCoverage.retained_on_both_roots
  FivePointEnergy.Tasks.G6.ReducedCoverage.strictOnBlock_of_retained
  FivePointEnergy.Tasks.G6.ReducedCoverage.fullDomain_of_blocks
  FivePointEnergy.Tasks.G6.ReducedCoverage.fullDomain_of_retained
  FivePointEnergy.Tasks.G6.ReducedCoverage.calculation_of_retained
  FivePointEnergy.Tasks.G6.Task_G6_10.Coverage.fullDomain_of_four_shards

namespace ShardLayout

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
  let paths := ShardLayout.leafPaths preliminaryPartition
  if args == ["--retained"] then
    IO.println (ShardLayout.retainedLayout paths).compress
    return
  unless args.isEmpty do
    throw (IO.userError "Use ShardLayout.lean with no arguments or with --retained.")
  let root0 ← ShardLayout.rootLayout initial paths
  let root1 ← ShardLayout.rootLayout extendedInitial paths
  IO.println (Json.mkObj [("root0", root0), ("root1", root1)]).compress
