module

public import FivePointEnergy.Tasks.G6.PairBatches.DiskMomentReplay

/-! Bounded reuse of the checked source partition in Root1023032.lean. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Batches.g3_root0_1012031.Root1023032

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open FivePointEnergy.Tasks.G6.PairBatches

def rootPath : List (Fin 4) := [1, 0, 2, 3, 0, 3, 2]

def shardRoot : Block := (preliminaryPartition.leafBlock initial rootPath).getD initial

theorem leaf_decoded : preliminaryPartition.leafBlock initial rootPath = some shardRoot := rfl

private abbrev boxAt := PairReplay.subBox (SecondMomentReplay.checkedRoot shardRoot (13 / 8))

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

private theorem part0 : StrictOnBlock .g3 (boxAt [(2, 0)]) :=
  DiskMomentReplay.replay_sound .g3 _ 1 [0x7] (by decide +kernel)

private theorem part1 : StrictOnBlock .g3 (boxAt [(2, 1), (3, 0)]) :=
  DiskMomentReplay.replay_sound .g3 _ 3 [0x440] (by decide +kernel)

private theorem part2 : StrictOnBlock .g3 (boxAt [(2, 1), (3, 1), (1, 0)]) :=
  DiskMomentReplay.replay_sound .g3 _ 5 [0x44400] (by decide +kernel)

private theorem part3 : StrictOnBlock .g3 (boxAt [(2, 1), (3, 1), (1, 1), (0, 0), (2, 0)]) :=
  DiskMomentReplay.replay_sound .g3 _ 1 [0x4] (by decide +kernel)

private theorem part4 : StrictOnBlock .g3 (boxAt [(2, 1), (3, 1), (1, 1), (0, 0), (2, 1), (3, 0)]) :=
  DiskMomentReplay.replay_sound .g3 _ 7 [0x4444410] (by decide +kernel)

private theorem part5 : StrictOnBlock .g3 (boxAt [(2, 1), (3, 1), (1, 1), (0, 0), (2, 1), (3, 1), (1, 0)]) :=
  DiskMomentReplay.replay_sound .g3 _ 1 [0x4] (by decide +kernel)

private theorem part6 : StrictOnBlock .g3 (boxAt [(2, 1), (3, 1), (1, 1), (0, 0), (2, 1), (3, 1), (1, 1)]) :=
  DiskMomentReplay.replay_sound .g3 _ 1 [0x4] (by decide +kernel)

private theorem part7 : StrictOnBlock .g3 (boxAt [(2, 1), (3, 1), (1, 1), (0, 0), (2, 1), (3, 1), (1, 2)]) :=
  DiskMomentReplay.replay_sound .g3 _ 19 [0x4144441444414410, 0x444] (by decide +kernel)

private theorem part8 : StrictOnBlock .g3 (boxAt [(2, 1), (3, 1), (1, 1), (0, 0), (2, 1), (3, 1), (1, 3)]) :=
  DiskMomentReplay.replay_sound .g3 _ 13 [0x4444424444142] (by decide +kernel)

private theorem part9 : StrictOnBlock .g3 (boxAt [(2, 1), (3, 1), (1, 1), (0, 0), (2, 1), (3, 2)]) :=
  DiskMomentReplay.replay_sound .g3 _ 1 [0x4] (by decide +kernel)

private theorem part10 : StrictOnBlock .g3 (boxAt [(2, 1), (3, 1), (1, 1), (0, 0), (2, 1), (3, 3)]) :=
  DiskMomentReplay.replay_sound .g3 _ 1 [0x4] (by decide +kernel)

private theorem part11 : StrictOnBlock .g3 (boxAt [(2, 1), (3, 1), (1, 1), (0, 0), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g3 _ 11 [0x46644441430] (by decide +kernel)

private theorem part12 : StrictOnBlock .g3 (boxAt [(2, 1), (3, 1), (1, 1), (0, 0), (2, 3)]) :=
  DiskMomentReplay.replay_sound .g3 _ 1 [0x4] (by decide +kernel)

private theorem part13 : StrictOnBlock .g3 (boxAt [(2, 1), (3, 1), (1, 1), (0, 1)]) :=
  DiskMomentReplay.replay_sound .g3 _ 1 [0x4] (by decide +kernel)

private theorem part14 : StrictOnBlock .g3 (boxAt [(2, 1), (3, 1), (1, 2), (0, 0), (2, 0)]) :=
  DiskMomentReplay.replay_sound .g3 _ 1 [0x4] (by decide +kernel)

private theorem part15 : StrictOnBlock .g3 (boxAt [(2, 1), (3, 1), (1, 2), (0, 0), (2, 1), (3, 0)]) :=
  DiskMomentReplay.replay_sound .g3 _ 15 [0x444424555441410] (by decide +kernel)

private theorem part16 : StrictOnBlock .g3 (boxAt [(2, 1), (3, 1), (1, 2), (0, 0), (2, 1), (3, 1), (1, 0)]) :=
  DiskMomentReplay.replay_sound .g3 _ 23 [0x424440444424142, 0x4444044] (by decide +kernel)

private theorem part17 : StrictOnBlock .g3 (boxAt [(2, 1), (3, 1), (1, 2), (0, 0), (2, 1), (3, 1), (1, 1), (1, 0), (2, 0)]) :=
  DiskMomentReplay.replay_sound .g3 _ 1 [0x4] (by decide +kernel)

private theorem part18 : StrictOnBlock .g3 (boxAt [(2, 1), (3, 1), (1, 2), (0, 0), (2, 1), (3, 1), (1, 1), (1, 0), (2, 1)]) :=
  DiskMomentReplay.replay_sound .g3 _ 15 [0x444435440444431] (by decide +kernel)

private theorem part19 : StrictOnBlock .g3 (boxAt [(2, 1), (3, 1), (1, 2), (0, 0), (2, 1), (3, 1), (1, 1), (1, 0), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g3 _ 13 [0x4444354404401] (by decide +kernel)

private theorem part20 : StrictOnBlock .g3 (boxAt [(2, 1), (3, 1), (1, 2), (0, 0), (2, 1), (3, 1), (1, 1), (1, 0), (2, 3)]) :=
  DiskMomentReplay.replay_sound .g3 _ 1 [0x4] (by decide +kernel)

private theorem part21 : StrictOnBlock .g3 (boxAt [(2, 1), (3, 1), (1, 2), (0, 0), (2, 1), (3, 1), (1, 1), (1, 1)]) :=
  DiskMomentReplay.replay_sound .g3 _ 7 [0x4554410] (by decide +kernel)

private theorem part22 : StrictOnBlock .g3 (boxAt [(2, 1), (3, 1), (1, 2), (0, 0), (2, 1), (3, 1), (1, 1), (1, 2)]) :=
  DiskMomentReplay.replay_sound .g3 _ 1 [0x5] (by decide +kernel)

private theorem part23 : StrictOnBlock .g3 (boxAt [(2, 1), (3, 1), (1, 2), (0, 0), (2, 1), (3, 1), (1, 1), (1, 3)]) :=
  DiskMomentReplay.replay_sound .g3 _ 1 [0x5] (by decide +kernel)

private theorem part24 : StrictOnBlock .g3 (boxAt [(2, 1), (3, 1), (1, 2), (0, 0), (2, 1), (3, 1), (1, 2)]) :=
  DiskMomentReplay.replay_sound .g3 _ 1 [0x5] (by decide +kernel)

private theorem part25 : StrictOnBlock .g3 (boxAt [(2, 1), (3, 1), (1, 2), (0, 0), (2, 1), (3, 1), (1, 3)]) :=
  DiskMomentReplay.replay_sound .g3 _ 7 [0x4444042] (by decide +kernel)

private theorem part26 : StrictOnBlock .g3 (boxAt [(2, 1), (3, 1), (1, 2), (0, 0), (2, 1), (3, 2)]) :=
  DiskMomentReplay.replay_sound .g3 _ 1 [0x4] (by decide +kernel)

private theorem part27 : StrictOnBlock .g3 (boxAt [(2, 1), (3, 1), (1, 2), (0, 0), (2, 1), (3, 3)]) :=
  DiskMomentReplay.replay_sound .g3 _ 1 [0x4] (by decide +kernel)

private theorem part28 : StrictOnBlock .g3 (boxAt [(2, 1), (3, 1), (1, 2), (0, 0), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g3 _ 23 [0x6644444404343430, 0x4444042] (by decide +kernel)

private theorem part29 : StrictOnBlock .g3 (boxAt [(2, 1), (3, 1), (1, 2), (0, 0), (2, 3)]) :=
  DiskMomentReplay.replay_sound .g3 _ 1 [0x4] (by decide +kernel)

private theorem part30 : StrictOnBlock .g3 (boxAt [(2, 1), (3, 1), (1, 2), (0, 1)]) :=
  DiskMomentReplay.replay_sound .g3 _ 5 [0x45441] (by decide +kernel)

private theorem part31 : StrictOnBlock .g3 (boxAt [(2, 1), (3, 1), (1, 3)]) :=
  DiskMomentReplay.replay_sound .g3 _ 13 [0x4444424444242] (by decide +kernel)

private theorem part32 : StrictOnBlock .g3 (boxAt [(2, 1), (3, 2)]) :=
  DiskMomentReplay.replay_sound .g3 _ 1 [0x7] (by decide +kernel)

private theorem part33 : StrictOnBlock .g3 (boxAt [(2, 1), (3, 3)]) :=
  DiskMomentReplay.replay_sound .g3 _ 1 [0x7] (by decide +kernel)

private theorem part34 : StrictOnBlock .g3 (boxAt [(2, 2)]) :=
  DiskMomentReplay.replay_sound .g3 _ 7 [0x7744043] (by decide +kernel)

private theorem part35 : StrictOnBlock .g3 (boxAt [(2, 3)]) :=
  DiskMomentReplay.replay_sound .g3 _ 1 [0x7] (by decide +kernel)

private theorem lower : StrictOnBlock .g3 (SecondMomentReplay.checkedRoot shardRoot (13 / 8)) :=
  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt []) 2
    part0
    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(2, 1)]) 3
      part1
      (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(2, 1), (3, 1)]) 1
        part2
        (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(2, 1), (3, 1), (1, 1)])
          (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(2, 1), (3, 1), (1, 1), (0, 0)]) 2
            part3
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(2, 1), (3, 1), (1, 1), (0, 0), (2, 1)]) 3
              part4
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(2, 1), (3, 1), (1, 1), (0, 0), (2, 1), (3, 1)]) 1
                part5
                part6
                part7
                part8)
              part9
              part10)
            part11
            part12)
          part13)
        (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(2, 1), (3, 1), (1, 2)])
          (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(2, 1), (3, 1), (1, 2), (0, 0)]) 2
            part14
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(2, 1), (3, 1), (1, 2), (0, 0), (2, 1)]) 3
              part15
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(2, 1), (3, 1), (1, 2), (0, 0), (2, 1), (3, 1)]) 1
                part16
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(2, 1), (3, 1), (1, 2), (0, 0), (2, 1), (3, 1), (1, 1)]) 1
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(2, 1), (3, 1), (1, 2), (0, 0), (2, 1), (3, 1), (1, 1), (1, 0)]) 2
                    part17
                    part18
                    part19
                    part20)
                  part21
                  part22
                  part23)
                part24
                part25)
              part26
              part27)
            part28
            part29)
          part30)
        part31)
      part32
      part33)
    part34
    part35)

theorem rootComparison : StrictOnBlock .g3 shardRoot :=
  SecondMomentReplay.full_root_sound (cutoff := 13 / 8)
    (fun q h => SecondMomentTail.energy_g3_gt_of_x q (by simpa only [Rat.cast_div, Rat.cast_ofNat] using h))
    lower

end FivePointEnergy.Tasks.G6.Batches.g3_root0_1012031.Root1023032
