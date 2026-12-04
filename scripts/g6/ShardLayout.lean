import Lean.Data.Json
import FivePointEnergy.G6.Partition

open Lean FivePointEnergy.G6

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

def rootLayout (box : Block) (paths : List (List (Fin 4))) : IO Json := do
  let mut leaves := #[]
  for path in paths do
    let some child := preliminaryPartition.leafBlock box path
      | throw (IO.userError "A preliminary leaf path could not be resolved.")
    let key := String.ofList (path.map (fun k => Char.ofNat ('0'.toNat + k.val)))
    leaves := leaves.push (toJson (key, endpoints child))
  pure <| Json.mkObj [("bounds", toJson (endpoints box)), ("leaves", .arr leaves)]

end ShardLayout

def main : IO Unit := do
  let paths := ShardLayout.leafPaths preliminaryPartition
  let root0 ← ShardLayout.rootLayout initial paths
  let root1 ← ShardLayout.rootLayout extendedInitial paths
  IO.println (Json.mkObj [("root0", root0), ("root1", root1)]).compress
