module

public import FivePointEnergy.Tasks.G6.PairBatches.DiskMomentReplay

/-! Bounded reuse of the checked source partition in Root1033120.lean. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Batches.g6_root0_1032031.Root1033120

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open FivePointEnergy.Tasks.G6.PairBatches

def rootPath : List (Fin 4) := [1, 0, 3, 3, 1, 2, 0]

def shardRoot : Block := (preliminaryPartition.leafBlock initial rootPath).getD initial

theorem leaf_decoded : preliminaryPartition.leafBlock initial rootPath = some shardRoot := rfl

private abbrev boxAt := PairReplay.subBox (SecondMomentReplay.checkedRoot shardRoot (43 / 32))

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

private theorem part0 : StrictOnBlock .g6 (boxAt [(1, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x6] (by decide +kernel)

private theorem part1 : StrictOnBlock .g6 (boxAt [(1, 1), (3, 0), (2, 0), (1, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x6] (by decide +kernel)

private theorem part2 : StrictOnBlock .g6 (boxAt [(1, 1), (3, 0), (2, 0), (1, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0xb] (by decide +kernel)

private theorem part3 : StrictOnBlock .g6 (boxAt [(1, 1), (3, 0), (2, 0), (1, 2), (0, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 13 [0x4445534424443] (by decide +kernel)

private theorem part4 : StrictOnBlock .g6 (boxAt [(1, 1), (3, 0), (2, 0), (1, 2), (0, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 17 [0x4444244442424443, 0x4] (by decide +kernel)

private theorem part5 : StrictOnBlock .g6 (boxAt [(1, 1), (3, 0), (2, 0), (1, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x6] (by decide +kernel)

private theorem part6 : StrictOnBlock .g6 (boxAt [(1, 1), (3, 0), (2, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 21 [0x3444402440443b61, 0x64444] (by decide +kernel)

private theorem part7 : StrictOnBlock .g6 (boxAt [(1, 1), (3, 0), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 9 [0x644883b61] (by decide +kernel)

private theorem part8 : StrictOnBlock .g6 (boxAt [(1, 1), (3, 0), (2, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 13 [0x688442b614853] (by decide +kernel)

private theorem part9 : StrictOnBlock .g6 (boxAt [(1, 1), (3, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x4] (by decide +kernel)

private theorem part10 : StrictOnBlock .g6 (boxAt [(1, 1), (3, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x4] (by decide +kernel)

private theorem part11 : StrictOnBlock .g6 (boxAt [(1, 1), (3, 3), (2, 0), (1, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x6] (by decide +kernel)

private theorem part12 : StrictOnBlock .g6 (boxAt [(1, 1), (3, 3), (2, 0), (1, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0xb] (by decide +kernel)

private theorem part13 : StrictOnBlock .g6 (boxAt [(1, 1), (3, 3), (2, 0), (1, 2), (0, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 15 [0x444444443360442] (by decide +kernel)

private theorem part14 : StrictOnBlock .g6 (boxAt [(1, 1), (3, 3), (2, 0), (1, 2), (0, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 19 [0x44444433b44b142, 0x444] (by decide +kernel)

private theorem part15 : StrictOnBlock .g6 (boxAt [(1, 1), (3, 3), (2, 0), (1, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x6] (by decide +kernel)

private theorem part16 : StrictOnBlock .g6 (boxAt [(1, 1), (3, 3), (2, 1), (1, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x6] (by decide +kernel)

private theorem part17 : StrictOnBlock .g6 (boxAt [(1, 1), (3, 3), (2, 1), (1, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0xb] (by decide +kernel)

private theorem part18 : StrictOnBlock .g6 (boxAt [(1, 1), (3, 3), (2, 1), (1, 2), (0, 0), (0, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x6] (by decide +kernel)

private theorem part19 : StrictOnBlock .g6 (boxAt [(1, 1), (3, 3), (2, 1), (1, 2), (0, 0), (0, 1), (3, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 17 [0x4443455543444422, 0x4] (by decide +kernel)

private theorem part20 : StrictOnBlock .g6 (boxAt [(1, 1), (3, 3), (2, 1), (1, 2), (0, 0), (0, 1), (3, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x4] (by decide +kernel)

private theorem part21 : StrictOnBlock .g6 (boxAt [(1, 1), (3, 3), (2, 1), (1, 2), (0, 0), (0, 1), (3, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x4] (by decide +kernel)

private theorem part22 : StrictOnBlock .g6 (boxAt [(1, 1), (3, 3), (2, 1), (1, 2), (0, 0), (0, 1), (3, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 13 [0x4444345455422] (by decide +kernel)

private theorem part23 : StrictOnBlock .g6 (boxAt [(1, 1), (3, 3), (2, 1), (1, 2), (0, 1), (3, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 17 [0x4443444444344422, 0x4] (by decide +kernel)

private theorem part24 : StrictOnBlock .g6 (boxAt [(1, 1), (3, 3), (2, 1), (1, 2), (0, 1), (3, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x4] (by decide +kernel)

private theorem part25 : StrictOnBlock .g6 (boxAt [(1, 1), (3, 3), (2, 1), (1, 2), (0, 1), (3, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x4] (by decide +kernel)

private theorem part26 : StrictOnBlock .g6 (boxAt [(1, 1), (3, 3), (2, 1), (1, 2), (0, 1), (3, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 9 [0x445455422] (by decide +kernel)

private theorem part27 : StrictOnBlock .g6 (boxAt [(1, 1), (3, 3), (2, 1), (1, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x6] (by decide +kernel)

private theorem part28 : StrictOnBlock .g6 (boxAt [(1, 1), (3, 3), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 17 [0x4444434444443432, 0x4] (by decide +kernel)

private theorem part29 : StrictOnBlock .g6 (boxAt [(1, 1), (3, 3), (2, 3), (1, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x6] (by decide +kernel)

private theorem part30 : StrictOnBlock .g6 (boxAt [(1, 1), (3, 3), (2, 3), (1, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0xb] (by decide +kernel)

private theorem part31 : StrictOnBlock .g6 (boxAt [(1, 1), (3, 3), (2, 3), (1, 2), (0, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 13 [0x4444444443342] (by decide +kernel)

private theorem part32 : StrictOnBlock .g6 (boxAt [(1, 1), (3, 3), (2, 3), (1, 2), (0, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 15 [0x444444444344023] (by decide +kernel)

private theorem part33 : StrictOnBlock .g6 (boxAt [(1, 1), (3, 3), (2, 3), (1, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x6] (by decide +kernel)

private theorem part34 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 0), (2, 0), (0, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 23 [0x4455342442440443, 0x4444442] (by decide +kernel)

private theorem part35 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 0), (2, 0), (0, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 25 [0x4442444b142442b1, 0xb44442444] (by decide +kernel)

private theorem part36 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 0), (2, 1), (0, 0), (3, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x4] (by decide +kernel)

private theorem part37 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 0), (2, 1), (0, 0), (3, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x4] (by decide +kernel)

private theorem part38 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 0), (2, 1), (0, 0), (3, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 3 [0x440] (by decide +kernel)

private theorem part39 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 0), (2, 1), (0, 0), (3, 3), (2, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 17 [0x4443444434444342, 0x4] (by decide +kernel)

private theorem part40 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 0), (2, 1), (0, 0), (3, 3), (2, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x4] (by decide +kernel)

private theorem part41 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 0), (2, 1), (0, 0), (3, 3), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x4] (by decide +kernel)

private theorem part42 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 0), (2, 1), (0, 0), (3, 3), (2, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 9 [0x444444432] (by decide +kernel)

private theorem part43 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 0), (2, 1), (0, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 23 [0xb444442b12440443, 0x4444344] (by decide +kernel)

private theorem part44 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 0), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 7 [0x4644610] (by decide +kernel)

private theorem part45 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 0), (2, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 9 [0x884440042] (by decide +kernel)

private theorem part46 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x4] (by decide +kernel)

private theorem part47 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 3 [0x440] (by decide +kernel)

private theorem part48 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 3), (0, 0), (2, 0), (2, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x4] (by decide +kernel)

private theorem part49 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 3), (0, 0), (2, 0), (2, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 3 [0x440] (by decide +kernel)

private theorem part50 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 3), (0, 0), (2, 0), (2, 2), (0, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 9 [0x444443442] (by decide +kernel)

private theorem part51 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 3), (0, 0), (2, 0), (2, 2), (0, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 21 [0x4444444344443423, 0x44442] (by decide +kernel)

private theorem part52 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 3), (0, 0), (2, 0), (2, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x4] (by decide +kernel)

private theorem part53 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 3), (0, 0), (2, 1), (1, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x6] (by decide +kernel)

private theorem part54 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 3), (0, 0), (2, 1), (1, 1), (0, 0), (2, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 9 [0x455543442] (by decide +kernel)

private theorem part55 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 3), (0, 0), (2, 1), (1, 1), (0, 0), (2, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 9 [0x555555433] (by decide +kernel)

private theorem part56 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 3), (0, 0), (2, 1), (1, 1), (0, 0), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 5 [0x44443] (by decide +kernel)

private theorem part57 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 3), (0, 0), (2, 1), (1, 1), (0, 0), (2, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 13 [0x4444344444433] (by decide +kernel)

private theorem part58 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 3), (0, 0), (2, 1), (1, 1), (0, 1), (2, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 25 [0x4461344555436142, 0x444615554] (by decide +kernel)

private theorem part59 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 3), (0, 0), (2, 1), (1, 1), (0, 1), (2, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 9 [0x555555433] (by decide +kernel)

private theorem part60 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 3), (0, 0), (2, 1), (1, 1), (0, 1), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 5 [0x44443] (by decide +kernel)

private theorem part61 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 3), (0, 0), (2, 1), (1, 1), (0, 1), (2, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 17 [0x4444442244444433, 0x4] (by decide +kernel)

private theorem part62 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 3), (0, 0), (2, 1), (1, 2), (2, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 15 [0x444441442444420] (by decide +kernel)

private theorem part63 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 3), (0, 0), (2, 1), (1, 2), (2, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 9 [0x555555433] (by decide +kernel)

private theorem part64 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 3), (0, 0), (2, 1), (1, 2), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 5 [0x44443] (by decide +kernel)

private theorem part65 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 3), (0, 0), (2, 1), (1, 2), (2, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 21 [0x4444344443444433, 0x44442] (by decide +kernel)

private theorem part66 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 3), (0, 0), (2, 1), (1, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x6] (by decide +kernel)

private theorem part67 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 3), (0, 0), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 17 [0x4444444324444343, 0x4] (by decide +kernel)

private theorem part68 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 3), (0, 0), (2, 3), (2, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 5 [0x44442] (by decide +kernel)

private theorem part69 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 3), (0, 0), (2, 3), (2, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 25 [0x4344444344442433, 0x444424444] (by decide +kernel)

private theorem part70 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 3), (0, 0), (2, 3), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 3 [0x440] (by decide +kernel)

private theorem part71 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 3), (0, 0), (2, 3), (2, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x4] (by decide +kernel)

private theorem part72 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 3), (0, 1), (2, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 21 [0x244444442b1442b1, 0xb4444] (by decide +kernel)

private theorem part73 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 3), (0, 1), (2, 1), (1, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0xb] (by decide +kernel)

private theorem part74 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 3), (0, 1), (2, 1), (1, 1), (2, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 17 [0x44442455543442b1, 0x4] (by decide +kernel)

private theorem part75 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 3), (0, 1), (2, 1), (1, 1), (2, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 9 [0x555555433] (by decide +kernel)

private theorem part76 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 3), (0, 1), (2, 1), (1, 1), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 5 [0x44443] (by decide +kernel)

private theorem part77 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 3), (0, 1), (2, 1), (1, 1), (2, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 17 [0x4443444443444433, 0x4] (by decide +kernel)

private theorem part78 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 3), (0, 1), (2, 1), (1, 2), (2, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 5 [0x44441] (by decide +kernel)

private theorem part79 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 3), (0, 1), (2, 1), (1, 2), (2, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 11 [0x55544444023] (by decide +kernel)

private theorem part80 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 3), (0, 1), (2, 1), (1, 2), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 5 [0x44443] (by decide +kernel)

private theorem part81 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 3), (0, 1), (2, 1), (1, 2), (2, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 11 [0x44044444413] (by decide +kernel)

private theorem part82 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 3), (0, 1), (2, 1), (1, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0xb] (by decide +kernel)

private theorem part83 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 3), (0, 1), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 13 [0x4444444442243] (by decide +kernel)

private theorem part84 : StrictOnBlock .g6 (boxAt [(1, 2), (3, 3), (0, 1), (2, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 19 [0x4440444433b44b12, 0x444] (by decide +kernel)

private theorem part85 : StrictOnBlock .g6 (boxAt [(1, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x6] (by decide +kernel)

private theorem lower : StrictOnBlock .g6 (SecondMomentReplay.checkedRoot shardRoot (43 / 32)) :=
  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt []) 1
    part0
    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 1)]) 3
      (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 1), (3, 0)]) 2
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 1), (3, 0), (2, 0)]) 1
          part1
          part2
          (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 1), (3, 0), (2, 0), (1, 2)])
            part3
            part4)
          part5)
        part6
        part7
        part8)
      part9
      part10
      (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 1), (3, 3)]) 2
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 1), (3, 3), (2, 0)]) 1
          part11
          part12
          (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 1), (3, 3), (2, 0), (1, 2)])
            part13
            part14)
          part15)
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 1), (3, 3), (2, 1)]) 1
          part16
          part17
          (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 1), (3, 3), (2, 1), (1, 2)])
            (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 1), (3, 3), (2, 1), (1, 2), (0, 0)])
              part18
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 1), (3, 3), (2, 1), (1, 2), (0, 0), (0, 1)]) 3
                part19
                part20
                part21
                part22))
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 1), (3, 3), (2, 1), (1, 2), (0, 1)]) 3
              part23
              part24
              part25
              part26))
          part27)
        part28
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 1), (3, 3), (2, 3)]) 1
          part29
          part30
          (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 1), (3, 3), (2, 3), (1, 2)])
            part31
            part32)
          part33)))
    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2)]) 3
      (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (3, 0)]) 2
        (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (3, 0), (2, 0)])
          part34
          part35)
        (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (3, 0), (2, 1)])
          (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (3, 0), (2, 1), (0, 0)]) 3
            part36
            part37
            part38
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (3, 0), (2, 1), (0, 0), (3, 3)]) 2
              part39
              part40
              part41
              part42))
          part43)
        part44
        part45)
      part46
      part47
      (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (3, 3)])
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (3, 3), (0, 0)]) 2
          (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (3, 3), (0, 0), (2, 0)]) 2
            part48
            part49
            (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (3, 3), (0, 0), (2, 0), (2, 2)])
              part50
              part51)
            part52)
          (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (3, 3), (0, 0), (2, 1)]) 1
            part53
            (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (3, 3), (0, 0), (2, 1), (1, 1)])
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (3, 3), (0, 0), (2, 1), (1, 1), (0, 0)]) 2
                part54
                part55
                part56
                part57)
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (3, 3), (0, 0), (2, 1), (1, 1), (0, 1)]) 2
                part58
                part59
                part60
                part61))
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (3, 3), (0, 0), (2, 1), (1, 2)]) 2
              part62
              part63
              part64
              part65)
            part66)
          part67
          (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (3, 3), (0, 0), (2, 3)]) 2
            part68
            part69
            part70
            part71))
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (3, 3), (0, 1)]) 2
          part72
          (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (3, 3), (0, 1), (2, 1)]) 1
            part73
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (3, 3), (0, 1), (2, 1), (1, 1)]) 2
              part74
              part75
              part76
              part77)
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (3, 3), (0, 1), (2, 1), (1, 2)]) 2
              part78
              part79
              part80
              part81)
            part82)
          part83
          part84)))
    part85)

theorem rootComparison : StrictOnBlock .g6 shardRoot :=
  SecondMomentReplay.full_root_sound (cutoff := 43 / 32)
    (fun q h => SecondMomentTail.energy_g6_gt_of_x q (by simpa only [Rat.cast_div, Rat.cast_ofNat] using h))
    lower

end FivePointEnergy.Tasks.G6.Batches.g6_root0_1032031.Root1033120
