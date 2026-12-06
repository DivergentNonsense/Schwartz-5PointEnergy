import FivePointEnergy.Tasks.G6.PairBatches.BinaryMomentReplay
import Verification.AxiomAudit

/-! 1023020: shared coordinate partition for one closed sextic and sharp-tenth subbox. -/

namespace PilotG6

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open FivePointEnergy.Tasks.G6.PairBatches

private def root : Block := (preliminaryPartition.leafBlock initial [1, 0, 2, 3, 0, 2, 0]).getD initial
private def lower := BinaryMomentReplay.subBox (SecondMomentReplay.checkedRoot root (39/32)) [(1, false), (2, true), (3, true), (4, true)]
private def boxAt := BinaryMomentReplay.subBox lower

set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 12000

private theorem part0 : StrictOnBlock .g6 (boxAt [(5, false), (4, false), (3, false)]) :=
  BinaryMomentReplay.replay_sound .g6 _ 1 [0x9] (by decide +kernel)

private theorem part1 : StrictOnBlock .g6 (boxAt [(5, false), (4, false), (3, true), (6, false)]) :=
  BinaryMomentReplay.replay_sound .g6 _ 11 [0x77772932571] (by decide +kernel)

private theorem part2 : StrictOnBlock .g6 (boxAt [(5, false), (4, false), (3, true), (6, true)]) :=
  BinaryMomentReplay.replay_sound .g6 _ 39 [0x7342490625774193, 0x6245774775907777, 0x7777776] (by decide +kernel)

private theorem part3 : StrictOnBlock .g6 (boxAt [(5, false), (4, true)]) :=
  BinaryMomentReplay.replay_sound .g6 _ 1 [0x9] (by decide +kernel)

private theorem part4 : StrictOnBlock .g6 (boxAt [(5, true)]) :=
  BinaryMomentReplay.replay_sound .g6 _ 1 [0x7] (by decide +kernel)

theorem commonSlabG6 : StrictOnBlock .g6 lower :=
  (BinaryMomentReplay.strictOnBlock_of_split (b := boxAt []) 5
  (BinaryMomentReplay.strictOnBlock_of_split (b := boxAt [(5, false)]) 4
    (BinaryMomentReplay.strictOnBlock_of_split (b := boxAt [(5, false), (4, false)]) 3
      part0
      (BinaryMomentReplay.strictOnBlock_of_split (b := boxAt [(5, false), (4, false), (3, true)]) 6
        part1
        part2))
    part3)
  part4)

#audit_axioms commonSlabG6

end PilotG6

namespace PilotG10SHARP

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open FivePointEnergy.Tasks.G6.PairBatches

private def root : Block := (preliminaryPartition.leafBlock initial [1, 0, 2, 3, 0, 2, 0]).getD initial
private def lower := BinaryMomentReplay.subBox (SecondMomentReplay.checkedRoot root (39/32)) [(1, false), (2, true), (3, true), (4, true)]
private def boxAt := BinaryMomentReplay.subBox lower

set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 12000

private theorem part0 : StrictOnBlock .g10Sharp (boxAt []) :=
  BinaryMomentReplay.replay_sound .g10Sharp _ 39 [0x9377793257169345, 0x4790e7490625e741, 0x79775e7] (by decide +kernel)

theorem commonSlabG10SHARP : StrictOnBlock .g10Sharp lower :=
  part0

#audit_axioms commonSlabG10SHARP

end PilotG10SHARP
