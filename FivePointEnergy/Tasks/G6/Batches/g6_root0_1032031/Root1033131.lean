module

public import FivePointEnergy.Tasks.G6.PairBatches.DiskMomentReplay

/-! Bounded reuse of the checked source partition in Root1033131.lean. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Batches.g6_root0_1032031.Root1033131

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open FivePointEnergy.Tasks.G6.PairBatches

def rootPath : List (Fin 4) := [1, 0, 3, 3, 1, 3, 1]

def shardRoot : Block := (preliminaryPartition.leafBlock initial rootPath).getD initial

theorem leaf_decoded : preliminaryPartition.leafBlock initial rootPath = some shardRoot := rfl

private abbrev boxAt := PairReplay.subBox (SecondMomentReplay.checkedRoot shardRoot (43 / 32))

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

private theorem part0 : StrictOnBlock .g6 (boxAt [(1, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x6] (by decide +kernel)

private theorem part1 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 0), (3, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x4] (by decide +kernel)

private theorem part2 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 0), (3, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 21 [0x4444244425545243, 0x44442] (by decide +kernel)

private theorem part3 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 0), (3, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 17 [0x444443b44b142b61, 0x6] (by decide +kernel)

private theorem part4 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 0), (3, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 9 [0x444442443] (by decide +kernel)

private theorem part5 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 1), (3, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 21 [0x2444355453444432, 0x44455] (by decide +kernel)

private theorem part6 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 1), (3, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x4] (by decide +kernel)

private theorem part7 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 1), (3, 2), (1, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x6] (by decide +kernel)

private theorem part8 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 1), (3, 2), (1, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0xb] (by decide +kernel)

private theorem part9 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 1), (3, 2), (1, 2), (2, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 23 [0x4345542455424430, 0x4444434] (by decide +kernel)

private theorem part10 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 1), (3, 2), (1, 2), (2, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 5 [0x55453] (by decide +kernel)

private theorem part11 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 1), (3, 2), (1, 2), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 5 [0x44443] (by decide +kernel)

private theorem part12 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 1), (3, 2), (1, 2), (2, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 5 [0x44443] (by decide +kernel)

private theorem part13 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 1), (3, 2), (1, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x6] (by decide +kernel)

private theorem part14 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 1), (3, 3), (2, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 13 [0x4455424455423] (by decide +kernel)

private theorem part15 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 1), (3, 3), (2, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x5] (by decide +kernel)

private theorem part16 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 1), (3, 3), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 13 [0x4445524444433] (by decide +kernel)

private theorem part17 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 1), (3, 3), (2, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 5 [0x44443] (by decide +kernel)

private theorem part18 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 9 [0x444434443] (by decide +kernel)

private theorem part19 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 13 [0x4444444432443] (by decide +kernel)

private theorem part20 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (3, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x4] (by decide +kernel)

private theorem part21 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (3, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 21 [0x444442543b44b142, 0xb44b1] (by decide +kernel)

private theorem part22 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (3, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 21 [0x2444443444b142b1, 0xb4444] (by decide +kernel)

private theorem part23 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (3, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 17 [0x44443b4444b1b142, 0x4] (by decide +kernel)

private theorem part24 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 1), (0, 0), (3, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 13 [0x4444443542443] (by decide +kernel)

private theorem part25 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 1), (0, 0), (3, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 9 [0x444444432] (by decide +kernel)

private theorem part26 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 1), (0, 0), (3, 2), (2, 0), (0, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 13 [0x4554535545342] (by decide +kernel)

private theorem part27 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 1), (0, 0), (3, 2), (2, 0), (0, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 17 [0x4443554535545342, 0x4] (by decide +kernel)

private theorem part28 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 1), (0, 0), (3, 2), (2, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 9 [0x555545353] (by decide +kernel)

private theorem part29 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 1), (0, 0), (3, 2), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 9 [0x444434443] (by decide +kernel)

private theorem part30 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 1), (0, 0), (3, 2), (2, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 5 [0x44443] (by decide +kernel)

private theorem part31 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 1), (0, 0), (3, 3), (1, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x6] (by decide +kernel)

private theorem part32 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 1), (0, 0), (3, 3), (1, 1), (2, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 9 [0x444435542] (by decide +kernel)

private theorem part33 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 1), (0, 0), (3, 3), (1, 1), (2, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x5] (by decide +kernel)

private theorem part34 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 1), (0, 0), (3, 3), (1, 1), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 17 [0x4455244443444433, 0x4] (by decide +kernel)

private theorem part35 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 1), (0, 0), (3, 3), (1, 1), (2, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 5 [0x44443] (by decide +kernel)

private theorem part36 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 1), (0, 0), (3, 3), (1, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 19 [0x4344404435455422, 0x444] (by decide +kernel)

private theorem part37 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 1), (0, 0), (3, 3), (1, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x6] (by decide +kernel)

private theorem part38 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 1), (0, 1), (3, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 9 [0x444542443] (by decide +kernel)

private theorem part39 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 1), (0, 1), (3, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 5 [0x44442] (by decide +kernel)

private theorem part40 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 1), (0, 1), (3, 2), (2, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 21 [0x2455453444b142b1, 0xb4444] (by decide +kernel)

private theorem part41 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 1), (0, 1), (3, 2), (2, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 5 [0x55453] (by decide +kernel)

private theorem part42 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 1), (0, 1), (3, 2), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 5 [0x44443] (by decide +kernel)

private theorem part43 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 1), (0, 1), (3, 2), (2, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 5 [0x44443] (by decide +kernel)

private theorem part44 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 1), (0, 1), (3, 3), (1, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0xb] (by decide +kernel)

private theorem part45 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 1), (0, 1), (3, 3), (1, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 19 [0x4344404435455422, 0x444] (by decide +kernel)

private theorem part46 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 1), (0, 1), (3, 3), (1, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 13 [0x4445424444343] (by decide +kernel)

private theorem part47 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 1), (0, 1), (3, 3), (1, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0xb] (by decide +kernel)

private theorem part48 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 17 [0x4443444444334443, 0xb] (by decide +kernel)

private theorem part49 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 17 [0x4444443444422443, 0x4] (by decide +kernel)

private theorem part50 : StrictOnBlock .g6 (boxAt [(1, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x6] (by decide +kernel)

private theorem lower : StrictOnBlock .g6 (SecondMomentReplay.checkedRoot shardRoot (43 / 32)) :=
  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt []) 1
    part0
    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 1)]) 2
      (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 1), (2, 0)]) 3
        part1
        part2
        part3
        part4)
      (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 1), (2, 1)]) 3
        part5
        part6
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 1), (2, 1), (3, 2)]) 1
          part7
          part8
          (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 1), (2, 1), (3, 2), (1, 2)]) 2
            part9
            part10
            part11
            part12)
          part13)
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 1), (2, 1), (3, 3)]) 2
          part14
          part15
          part16
          part17))
      part18
      part19)
    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2)]) 2
      (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (2, 0)]) 3
        part20
        part21
        part22
        part23)
      (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (2, 1)])
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (2, 1), (0, 0)]) 3
          part24
          part25
          (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (2, 1), (0, 0), (3, 2)]) 2
            (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (2, 1), (0, 0), (3, 2), (2, 0)])
              part26
              part27)
            part28
            part29
            part30)
          (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (2, 1), (0, 0), (3, 3)]) 1
            part31
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (2, 1), (0, 0), (3, 3), (1, 1)]) 2
              part32
              part33
              part34
              part35)
            part36
            part37))
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (2, 1), (0, 1)]) 3
          part38
          part39
          (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (2, 1), (0, 1), (3, 2)]) 2
            part40
            part41
            part42
            part43)
          (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (2, 1), (0, 1), (3, 3)]) 1
            part44
            part45
            part46
            part47)))
      part48
      part49)
    part50)

theorem rootComparison : StrictOnBlock .g6 shardRoot :=
  SecondMomentReplay.full_root_sound (cutoff := 43 / 32)
    (fun q h => SecondMomentTail.energy_g6_gt_of_x q (by simpa only [Rat.cast_div, Rat.cast_ofNat] using h))
    lower

end FivePointEnergy.Tasks.G6.Batches.g6_root0_1032031.Root1033131
