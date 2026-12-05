module

public import FivePointEnergy.Tasks.G6.PairBatches.DiskMomentReplay

/-! Bounded reuse of the checked source partition in Root1033131.lean. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Batches.g3_root0_1033131.Root1033131

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open FivePointEnergy.Tasks.G6.PairBatches

def rootPath : List (Fin 4) := [1, 0, 3, 3, 1, 3, 1]

def shardRoot : Block := (preliminaryPartition.leafBlock initial rootPath).getD initial

theorem leaf_decoded : preliminaryPartition.leafBlock initial rootPath = some shardRoot := rfl

private abbrev boxAt := PairReplay.subBox (SecondMomentReplay.checkedRoot shardRoot (13 / 8))

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

private theorem part0 : StrictOnBlock .g3 (boxAt [(1, 0)]) :=
  DiskMomentReplay.replay_sound .g3 _ 1 [0x7] (by decide +kernel)

private theorem part1 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 0), (3, 0)]) :=
  DiskMomentReplay.replay_sound .g3 _ 1 [0x4] (by decide +kernel)

private theorem part2 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 0), (3, 1), (3, 0)]) :=
  DiskMomentReplay.replay_sound .g3 _ 5 [0x44442] (by decide +kernel)

private theorem part3 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 0), (3, 1), (3, 1)]) :=
  DiskMomentReplay.replay_sound .g3 _ 5 [0x55452] (by decide +kernel)

private theorem part4 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 0), (3, 1), (3, 2), (2, 0)]) :=
  DiskMomentReplay.replay_sound .g3 _ 5 [0xb44b1] (by decide +kernel)

private theorem part5 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 0), (3, 1), (3, 2), (2, 1)]) :=
  DiskMomentReplay.replay_sound .g3 _ 9 [0xb44b14442] (by decide +kernel)

private theorem part6 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 0), (3, 1), (3, 2), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g3 _ 5 [0x44553] (by decide +kernel)

private theorem part7 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 0), (3, 1), (3, 2), (2, 3)]) :=
  DiskMomentReplay.replay_sound .g3 _ 13 [0x44b44b1b44b12] (by decide +kernel)

private theorem part8 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 0), (3, 1), (3, 3)]) :=
  DiskMomentReplay.replay_sound .g3 _ 5 [0x44442] (by decide +kernel)

private theorem part9 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 0), (3, 2), (1, 0)]) :=
  DiskMomentReplay.replay_sound .g3 _ 1 [0xb] (by decide +kernel)

private theorem part10 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 0), (3, 2), (1, 1)]) :=
  DiskMomentReplay.replay_sound .g3 _ 7 [0x4444420] (by decide +kernel)

private theorem part11 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 0), (3, 2), (1, 2), (2, 0)]) :=
  DiskMomentReplay.replay_sound .g3 _ 1 [0x4] (by decide +kernel)

private theorem part12 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 0), (3, 2), (1, 2), (2, 1)]) :=
  DiskMomentReplay.replay_sound .g3 _ 13 [0x4444424444241] (by decide +kernel)

private theorem part13 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 0), (3, 2), (1, 2), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g3 _ 9 [0x444444343] (by decide +kernel)

private theorem part14 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 0), (3, 2), (1, 2), (2, 3)]) :=
  DiskMomentReplay.replay_sound .g3 _ 5 [0x44442] (by decide +kernel)

private theorem part15 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 0), (3, 2), (1, 3)]) :=
  DiskMomentReplay.replay_sound .g3 _ 1 [0xb] (by decide +kernel)

private theorem part16 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 0), (3, 3)]) :=
  DiskMomentReplay.replay_sound .g3 _ 13 [0x4444424444243] (by decide +kernel)

private theorem part17 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 1), (3, 0), (2, 0)]) :=
  DiskMomentReplay.replay_sound .g3 _ 9 [0x444434443] (by decide +kernel)

private theorem part18 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 1), (3, 0), (2, 1)]) :=
  DiskMomentReplay.replay_sound .g3 _ 5 [0x55453] (by decide +kernel)

private theorem part19 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 1), (3, 0), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g3 _ 17 [0xb44b155244552443, 0x4] (by decide +kernel)

private theorem part20 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 1), (3, 0), (2, 3)]) :=
  DiskMomentReplay.replay_sound .g3 _ 5 [0x44443] (by decide +kernel)

private theorem part21 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 1), (3, 1)]) :=
  DiskMomentReplay.replay_sound .g3 _ 9 [0x444444432] (by decide +kernel)

private theorem part22 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 1), (3, 2), (1, 0)]) :=
  DiskMomentReplay.replay_sound .g3 _ 1 [0xb] (by decide +kernel)

private theorem part23 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 1), (3, 2), (1, 1)]) :=
  DiskMomentReplay.replay_sound .g3 _ 7 [0x4444420] (by decide +kernel)

private theorem part24 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 1), (3, 2), (1, 2), (2, 0), (0, 0), (3, 0)]) :=
  DiskMomentReplay.replay_sound .g3 _ 5 [0x45542] (by decide +kernel)

private theorem part25 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 1), (3, 2), (1, 2), (2, 0), (0, 0), (3, 1)]) :=
  DiskMomentReplay.replay_sound .g3 _ 7 [0x4444042] (by decide +kernel)

private theorem part26 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 1), (3, 2), (1, 2), (2, 0), (0, 0), (3, 2)]) :=
  DiskMomentReplay.replay_sound .g3 _ 13 [0x4444355444412] (by decide +kernel)

private theorem part27 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 1), (3, 2), (1, 2), (2, 0), (0, 0), (3, 3)]) :=
  DiskMomentReplay.replay_sound .g3 _ 9 [0x455444412] (by decide +kernel)

private theorem part28 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 1), (3, 2), (1, 2), (2, 0), (0, 1)]) :=
  DiskMomentReplay.replay_sound .g3 _ 13 [0x4444344443443] (by decide +kernel)

private theorem part29 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 1), (3, 2), (1, 2), (2, 1)]) :=
  DiskMomentReplay.replay_sound .g3 _ 11 [0x55444442053] (by decide +kernel)

private theorem part30 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 1), (3, 2), (1, 2), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g3 _ 9 [0x444434443] (by decide +kernel)

private theorem part31 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 1), (3, 2), (1, 2), (2, 3)]) :=
  DiskMomentReplay.replay_sound .g3 _ 5 [0x44443] (by decide +kernel)

private theorem part32 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 1), (3, 2), (1, 3)]) :=
  DiskMomentReplay.replay_sound .g3 _ 1 [0xb] (by decide +kernel)

private theorem part33 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 1), (3, 3), (2, 0)]) :=
  DiskMomentReplay.replay_sound .g3 _ 25 [0x4443245542455423, 0x455424554] (by decide +kernel)

private theorem part34 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 1), (3, 3), (2, 1)]) :=
  DiskMomentReplay.replay_sound .g3 _ 1 [0x5] (by decide +kernel)

private theorem part35 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 1), (3, 3), (2, 2), (3, 0)]) :=
  DiskMomentReplay.replay_sound .g3 _ 21 [0x4455244552b44b13, 0xb44b1] (by decide +kernel)

private theorem part36 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 1), (3, 3), (2, 2), (3, 1)]) :=
  DiskMomentReplay.replay_sound .g3 _ 5 [0x44552] (by decide +kernel)

private theorem part37 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 1), (3, 3), (2, 2), (3, 2)]) :=
  DiskMomentReplay.replay_sound .g3 _ 5 [0x44552] (by decide +kernel)

private theorem part38 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 1), (3, 3), (2, 2), (3, 3)]) :=
  DiskMomentReplay.replay_sound .g3 _ 5 [0x44552] (by decide +kernel)

private theorem part39 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 1), (3, 3), (2, 3)]) :=
  DiskMomentReplay.replay_sound .g3 _ 5 [0x44443] (by decide +kernel)

private theorem part40 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g3 _ 13 [0x4444444234443] (by decide +kernel)

private theorem part41 : StrictOnBlock .g3 (boxAt [(1, 1), (2, 3)]) :=
  DiskMomentReplay.replay_sound .g3 _ 17 [0x4444443444432443, 0x4] (by decide +kernel)

private theorem part42 : StrictOnBlock .g3 (boxAt [(1, 2), (2, 0), (3, 0)]) :=
  DiskMomentReplay.replay_sound .g3 _ 1 [0x4] (by decide +kernel)

private theorem part43 : StrictOnBlock .g3 (boxAt [(1, 2), (2, 0), (3, 1), (2, 0)]) :=
  DiskMomentReplay.replay_sound .g3 _ 3 [0x440] (by decide +kernel)

private theorem part44 : StrictOnBlock .g3 (boxAt [(1, 2), (2, 0), (3, 1), (2, 1)]) :=
  DiskMomentReplay.replay_sound .g3 _ 9 [0x444444141] (by decide +kernel)

private theorem part45 : StrictOnBlock .g3 (boxAt [(1, 2), (2, 0), (3, 1), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g3 _ 11 [0x44444402543] (by decide +kernel)

private theorem part46 : StrictOnBlock .g3 (boxAt [(1, 2), (2, 0), (3, 1), (2, 3)]) :=
  DiskMomentReplay.replay_sound .g3 _ 9 [0x444444141] (by decide +kernel)

private theorem part47 : StrictOnBlock .g3 (boxAt [(1, 2), (2, 0), (3, 2), (1, 0)]) :=
  DiskMomentReplay.replay_sound .g3 _ 1 [0x4] (by decide +kernel)

private theorem part48 : StrictOnBlock .g3 (boxAt [(1, 2), (2, 0), (3, 2), (1, 1)]) :=
  DiskMomentReplay.replay_sound .g3 _ 21 [0x4244442434444142, 0x44444] (by decide +kernel)

private theorem part49 : StrictOnBlock .g3 (boxAt [(1, 2), (2, 0), (3, 2), (1, 2)]) :=
  DiskMomentReplay.replay_sound .g3 _ 9 [0x444441442] (by decide +kernel)

private theorem part50 : StrictOnBlock .g3 (boxAt [(1, 2), (2, 0), (3, 2), (1, 3)]) :=
  DiskMomentReplay.replay_sound .g3 _ 1 [0x4] (by decide +kernel)

private theorem part51 : StrictOnBlock .g3 (boxAt [(1, 2), (2, 0), (3, 3)]) :=
  DiskMomentReplay.replay_sound .g3 _ 17 [0x4444344444414142, 0x4] (by decide +kernel)

private theorem part52 : StrictOnBlock .g3 (boxAt [(1, 2), (2, 1), (0, 0), (3, 0)]) :=
  DiskMomentReplay.replay_sound .g3 _ 19 [0x443444443542443, 0x444] (by decide +kernel)

private theorem part53 : StrictOnBlock .g3 (boxAt [(1, 2), (2, 1), (0, 0), (3, 1)]) :=
  DiskMomentReplay.replay_sound .g3 _ 15 [0x444440044404432] (by decide +kernel)

private theorem part54 : StrictOnBlock .g3 (boxAt [(1, 2), (2, 1), (0, 0), (3, 2), (2, 0), (0, 0)]) :=
  DiskMomentReplay.replay_sound .g3 _ 27 [0x3554405344404432, 0x44404435545] (by decide +kernel)

private theorem part55 : StrictOnBlock .g3 (boxAt [(1, 2), (2, 1), (0, 0), (3, 2), (2, 0), (0, 1)]) :=
  DiskMomentReplay.replay_sound .g3 _ 25 [0x3554405344404432, 0x444435545] (by decide +kernel)

private theorem part56 : StrictOnBlock .g3 (boxAt [(1, 2), (2, 1), (0, 0), (3, 2), (2, 1)]) :=
  DiskMomentReplay.replay_sound .g3 _ 9 [0x555545353] (by decide +kernel)

private theorem part57 : StrictOnBlock .g3 (boxAt [(1, 2), (2, 1), (0, 0), (3, 2), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g3 _ 9 [0x444434443] (by decide +kernel)

private theorem part58 : StrictOnBlock .g3 (boxAt [(1, 2), (2, 1), (0, 0), (3, 2), (2, 3)]) :=
  DiskMomentReplay.replay_sound .g3 _ 9 [0x444443443] (by decide +kernel)

private theorem part59 : StrictOnBlock .g3 (boxAt [(1, 2), (2, 1), (0, 0), (3, 3), (1, 0)]) :=
  DiskMomentReplay.replay_sound .g3 _ 1 [0x4] (by decide +kernel)

private theorem part60 : StrictOnBlock .g3 (boxAt [(1, 2), (2, 1), (0, 0), (3, 3), (1, 1), (2, 0)]) :=
  DiskMomentReplay.replay_sound .g3 _ 13 [0x4444355444412] (by decide +kernel)

private theorem part61 : StrictOnBlock .g3 (boxAt [(1, 2), (2, 1), (0, 0), (3, 3), (1, 1), (2, 1)]) :=
  DiskMomentReplay.replay_sound .g3 _ 1 [0x5] (by decide +kernel)

private theorem part62 : StrictOnBlock .g3 (boxAt [(1, 2), (2, 1), (0, 0), (3, 3), (1, 1), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g3 _ 21 [0x4455244443444433, 0x44443] (by decide +kernel)

private theorem part63 : StrictOnBlock .g3 (boxAt [(1, 2), (2, 1), (0, 0), (3, 3), (1, 1), (2, 3)]) :=
  DiskMomentReplay.replay_sound .g3 _ 9 [0x444443443] (by decide +kernel)

private theorem part64 : StrictOnBlock .g3 (boxAt [(1, 2), (2, 1), (0, 0), (3, 3), (1, 2)]) :=
  DiskMomentReplay.replay_sound .g3 _ 23 [0x4435444435544022, 0x4444344] (by decide +kernel)

private theorem part65 : StrictOnBlock .g3 (boxAt [(1, 2), (2, 1), (0, 0), (3, 3), (1, 3)]) :=
  DiskMomentReplay.replay_sound .g3 _ 1 [0x4] (by decide +kernel)

private theorem part66 : StrictOnBlock .g3 (boxAt [(1, 2), (2, 1), (0, 1), (3, 0)]) :=
  DiskMomentReplay.replay_sound .g3 _ 13 [0x4444144542443] (by decide +kernel)

private theorem part67 : StrictOnBlock .g3 (boxAt [(1, 2), (2, 1), (0, 1), (3, 1)]) :=
  DiskMomentReplay.replay_sound .g3 _ 5 [0x44442] (by decide +kernel)

private theorem part68 : StrictOnBlock .g3 (boxAt [(1, 2), (2, 1), (0, 1), (3, 2), (2, 0)]) :=
  DiskMomentReplay.replay_sound .g3 _ 23 [0x4055453444414241, 0x4444424] (by decide +kernel)

private theorem part69 : StrictOnBlock .g3 (boxAt [(1, 2), (2, 1), (0, 1), (3, 2), (2, 1)]) :=
  DiskMomentReplay.replay_sound .g3 _ 5 [0x55453] (by decide +kernel)

private theorem part70 : StrictOnBlock .g3 (boxAt [(1, 2), (2, 1), (0, 1), (3, 2), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g3 _ 5 [0x44443] (by decide +kernel)

private theorem part71 : StrictOnBlock .g3 (boxAt [(1, 2), (2, 1), (0, 1), (3, 2), (2, 3)]) :=
  DiskMomentReplay.replay_sound .g3 _ 5 [0x44443] (by decide +kernel)

private theorem part72 : StrictOnBlock .g3 (boxAt [(1, 2), (2, 1), (0, 1), (3, 3), (1, 0)]) :=
  DiskMomentReplay.replay_sound .g3 _ 5 [0x44542] (by decide +kernel)

private theorem part73 : StrictOnBlock .g3 (boxAt [(1, 2), (2, 1), (0, 1), (3, 3), (1, 1)]) :=
  DiskMomentReplay.replay_sound .g3 _ 17 [0x4443444435455422, 0x4] (by decide +kernel)

private theorem part74 : StrictOnBlock .g3 (boxAt [(1, 2), (2, 1), (0, 1), (3, 3), (1, 2)]) :=
  DiskMomentReplay.replay_sound .g3 _ 13 [0x4445424444343] (by decide +kernel)

private theorem part75 : StrictOnBlock .g3 (boxAt [(1, 2), (2, 1), (0, 1), (3, 3), (1, 3)]) :=
  DiskMomentReplay.replay_sound .g3 _ 3 [0x440] (by decide +kernel)

private theorem part76 : StrictOnBlock .g3 (boxAt [(1, 2), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g3 _ 13 [0x4444444334443] (by decide +kernel)

private theorem part77 : StrictOnBlock .g3 (boxAt [(1, 2), (2, 3)]) :=
  DiskMomentReplay.replay_sound .g3 _ 21 [0x4434444443422443, 0x44444] (by decide +kernel)

private theorem part78 : StrictOnBlock .g3 (boxAt [(1, 3)]) :=
  DiskMomentReplay.replay_sound .g3 _ 1 [0x7] (by decide +kernel)

private theorem lower : StrictOnBlock .g3 (SecondMomentReplay.checkedRoot shardRoot (13 / 8)) :=
  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt []) 1
    part0
    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 1)]) 2
      (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 1), (2, 0)]) 3
        part1
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 1), (2, 0), (3, 1)]) 3
          part2
          part3
          (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 1), (2, 0), (3, 1), (3, 2)]) 2
            part4
            part5
            part6
            part7)
          part8)
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 1), (2, 0), (3, 2)]) 1
          part9
          part10
          (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 1), (2, 0), (3, 2), (1, 2)]) 2
            part11
            part12
            part13
            part14)
          part15)
        part16)
      (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 1), (2, 1)]) 3
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 1), (2, 1), (3, 0)]) 2
          part17
          part18
          part19
          part20)
        part21
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 1), (2, 1), (3, 2)]) 1
          part22
          part23
          (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 1), (2, 1), (3, 2), (1, 2)]) 2
            (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 1), (2, 1), (3, 2), (1, 2), (2, 0)])
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 1), (2, 1), (3, 2), (1, 2), (2, 0), (0, 0)]) 3
                part24
                part25
                part26
                part27)
              part28)
            part29
            part30
            part31)
          part32)
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 1), (2, 1), (3, 3)]) 2
          part33
          part34
          (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 1), (2, 1), (3, 3), (2, 2)]) 3
            part35
            part36
            part37
            part38)
          part39))
      part40
      part41)
    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2)]) 2
      (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (2, 0)]) 3
        part42
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (2, 0), (3, 1)]) 2
          part43
          part44
          part45
          part46)
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (2, 0), (3, 2)]) 1
          part47
          part48
          part49
          part50)
        part51)
      (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (2, 1)])
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (2, 1), (0, 0)]) 3
          part52
          part53
          (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (2, 1), (0, 0), (3, 2)]) 2
            (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (2, 1), (0, 0), (3, 2), (2, 0)])
              part54
              part55)
            part56
            part57
            part58)
          (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (2, 1), (0, 0), (3, 3)]) 1
            part59
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (2, 1), (0, 0), (3, 3), (1, 1)]) 2
              part60
              part61
              part62
              part63)
            part64
            part65))
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (2, 1), (0, 1)]) 3
          part66
          part67
          (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (2, 1), (0, 1), (3, 2)]) 2
            part68
            part69
            part70
            part71)
          (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (2, 1), (0, 1), (3, 3)]) 1
            part72
            part73
            part74
            part75)))
      part76
      part77)
    part78)

theorem rootComparison : StrictOnBlock .g3 shardRoot :=
  SecondMomentReplay.full_root_sound (cutoff := 13 / 8)
    (fun q h => SecondMomentTail.energy_g3_gt_of_x q (by simpa only [Rat.cast_div, Rat.cast_ofNat] using h))
    lower

end FivePointEnergy.Tasks.G6.Batches.g3_root0_1033131.Root1033131
