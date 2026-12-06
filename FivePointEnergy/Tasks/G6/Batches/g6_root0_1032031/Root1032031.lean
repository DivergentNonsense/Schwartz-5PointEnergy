module

public import FivePointEnergy.Tasks.G6.PairBatches.DiskMomentReplay

/-! Bounded reuse of the checked source partition in Root1032031.lean. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Batches.g6_root0_1032031.Root1032031

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open FivePointEnergy.Tasks.G6.PairBatches

def rootPath : List (Fin 4) := [1, 0, 3, 2, 0, 3, 1]

def shardRoot : Block := (preliminaryPartition.leafBlock initial rootPath).getD initial

theorem leaf_decoded : preliminaryPartition.leafBlock initial rootPath = some shardRoot := rfl

private abbrev boxAt := PairReplay.subBox (SecondMomentReplay.checkedRoot shardRoot (43 / 32))

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

private theorem part0 : StrictOnBlock .g6 (boxAt [(1, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x6] (by decide +kernel)

private theorem part1 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 0), (3, 0), (1, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x6] (by decide +kernel)

private theorem part2 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 0), (3, 0), (1, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0xb] (by decide +kernel)

private theorem part3 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 0), (3, 0), (1, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 27 [0x4344455244344420, 0x44455244524] (by decide +kernel)

private theorem part4 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 0), (3, 0), (1, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x6] (by decide +kernel)

private theorem part5 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 0), (3, 1), (1, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x6] (by decide +kernel)

private theorem part6 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 0), (3, 1), (1, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0xb] (by decide +kernel)

private theorem part7 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 0), (3, 1), (1, 2), (0, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 17 [0x4442444344444432, 0x4] (by decide +kernel)

private theorem part8 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 0), (3, 1), (1, 2), (0, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 21 [0x4443445444344432, 0x44443] (by decide +kernel)

private theorem part9 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 0), (3, 1), (1, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x6] (by decide +kernel)

private theorem part10 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 0), (3, 2), (1, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x6] (by decide +kernel)

private theorem part11 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 0), (3, 2), (1, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0xb] (by decide +kernel)

private theorem part12 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 0), (3, 2), (1, 2), (0, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 25 [0x5523445555453532, 0x445524444] (by decide +kernel)

private theorem part13 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 0), (3, 2), (1, 2), (0, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 21 [0x4444443344554532, 0x44443] (by decide +kernel)

private theorem part14 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 0), (3, 2), (1, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x6] (by decide +kernel)

private theorem part15 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 0), (3, 3), (1, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x6] (by decide +kernel)

private theorem part16 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 0), (3, 3), (1, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0xb] (by decide +kernel)

private theorem part17 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 0), (3, 3), (1, 2), (2, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x5] (by decide +kernel)

private theorem part18 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 0), (3, 3), (1, 2), (2, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 3 [0x440] (by decide +kernel)

private theorem part19 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 0), (3, 3), (1, 2), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 3 [0x440] (by decide +kernel)

private theorem part20 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 0), (3, 3), (1, 2), (2, 3), (0, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 13 [0x4445524455243] (by decide +kernel)

private theorem part21 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 0), (3, 3), (1, 2), (2, 3), (0, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 17 [0x4444344552444433, 0x4] (by decide +kernel)

private theorem part22 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 0), (3, 3), (1, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x6] (by decide +kernel)

private theorem part23 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x4] (by decide +kernel)

private theorem part24 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x4] (by decide +kernel)

private theorem part25 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 3), (3, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 11 [0x64488340b61] (by decide +kernel)

private theorem part26 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 3), (3, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 7 [0x6440b61] (by decide +kernel)

private theorem part27 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 3), (3, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 11 [0x44440444432] (by decide +kernel)

private theorem part28 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 3), (3, 3), (1, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x6] (by decide +kernel)

private theorem part29 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 3), (3, 3), (1, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0xb] (by decide +kernel)

private theorem part30 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 3), (3, 3), (1, 2), (0, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 13 [0x4444444442432] (by decide +kernel)

private theorem part31 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 3), (3, 3), (1, 2), (0, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 15 [0x444444444344032] (by decide +kernel)

private theorem part32 : StrictOnBlock .g6 (boxAt [(1, 1), (2, 3), (3, 3), (1, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x6] (by decide +kernel)

private theorem part33 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0xb] (by decide +kernel)

private theorem part34 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 1), (3, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 23 [0x3b14455244520443, 0x4444444] (by decide +kernel)

private theorem part35 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 1), (3, 1), (0, 0), (2, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 13 [0x5444424434443] (by decide +kernel)

private theorem part36 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 1), (3, 1), (0, 0), (2, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x4] (by decide +kernel)

private theorem part37 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 1), (3, 1), (0, 0), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 3 [0x440] (by decide +kernel)

private theorem part38 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 1), (3, 1), (0, 0), (2, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 13 [0x4455244434443] (by decide +kernel)

private theorem part39 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 1), (3, 1), (0, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 25 [0x4404405444344432, 0x444434443] (by decide +kernel)

private theorem part40 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 1), (3, 2), (0, 0), (2, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 9 [0x555545353] (by decide +kernel)

private theorem part41 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 1), (3, 2), (0, 0), (2, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x4] (by decide +kernel)

private theorem part42 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 1), (3, 2), (0, 0), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 3 [0x440] (by decide +kernel)

private theorem part43 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 1), (3, 2), (0, 0), (2, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 17 [0x4552444434445523, 0x4] (by decide +kernel)

private theorem part44 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 1), (3, 2), (0, 1), (2, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 9 [0x555545353] (by decide +kernel)

private theorem part45 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 1), (3, 2), (0, 1), (2, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 3 [0x440] (by decide +kernel)

private theorem part46 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 1), (3, 2), (0, 1), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 5 [0x44442] (by decide +kernel)

private theorem part47 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 1), (3, 2), (0, 1), (2, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 13 [0x4444344444433] (by decide +kernel)

private theorem part48 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 1), (3, 3), (0, 0), (2, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x5] (by decide +kernel)

private theorem part49 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 1), (3, 3), (0, 0), (2, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x4] (by decide +kernel)

private theorem part50 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 1), (3, 3), (0, 0), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 3 [0x440] (by decide +kernel)

private theorem part51 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 1), (3, 3), (0, 0), (2, 3), (3, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 5 [0x44443] (by decide +kernel)

private theorem part52 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 1), (3, 3), (0, 0), (2, 3), (3, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 13 [0x4444344443552] (by decide +kernel)

private theorem part53 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 1), (3, 3), (0, 0), (2, 3), (3, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 13 [0x4444344443552] (by decide +kernel)

private theorem part54 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 1), (3, 3), (0, 0), (2, 3), (3, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x4] (by decide +kernel)

private theorem part55 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 1), (3, 3), (0, 1), (2, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x5] (by decide +kernel)

private theorem part56 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 1), (3, 3), (0, 1), (2, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 5 [0x54452] (by decide +kernel)

private theorem part57 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 1), (3, 3), (0, 1), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 5 [0x44442] (by decide +kernel)

private theorem part58 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 1), (3, 3), (0, 1), (2, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 21 [0x434440552444433, 0x44444] (by decide +kernel)

private theorem part59 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 2), (3, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 9 [0x444441443] (by decide +kernel)

private theorem part60 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 2), (3, 1), (0, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 27 [0x444435444344432, 0x44442444344] (by decide +kernel)

private theorem part61 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 2), (3, 1), (0, 1), (2, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 9 [0x444414443] (by decide +kernel)

private theorem part62 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 2), (3, 1), (0, 1), (2, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 5 [0x44443] (by decide +kernel)

private theorem part63 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 2), (3, 1), (0, 1), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 9 [0x444434443] (by decide +kernel)

private theorem part64 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 2), (3, 1), (0, 1), (2, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 9 [0x444424443] (by decide +kernel)

private theorem part65 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 2), (3, 2), (2, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 9 [0x555545353] (by decide +kernel)

private theorem part66 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 2), (3, 2), (2, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 7 [0x4404400] (by decide +kernel)

private theorem part67 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 2), (3, 2), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 11 [0x44442444420] (by decide +kernel)

private theorem part68 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 2), (3, 2), (2, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 23 [0x4403440444405523, 0x4404404] (by decide +kernel)

private theorem part69 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 2), (3, 3), (3, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x4] (by decide +kernel)

private theorem part70 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 2), (3, 3), (3, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 17 [0x4444344344044052, 0x4] (by decide +kernel)

private theorem part71 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 2), (3, 3), (3, 2), (3, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 5 [0x44452] (by decide +kernel)

private theorem part72 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 2), (3, 3), (3, 2), (3, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 15 [0x444434444244052] (by decide +kernel)

private theorem part73 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 2), (3, 3), (3, 2), (3, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 9 [0x440444052] (by decide +kernel)

private theorem part74 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 2), (3, 3), (3, 2), (3, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x4] (by decide +kernel)

private theorem part75 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 2), (3, 3), (3, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x4] (by decide +kernel)

private theorem part76 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 0), (1, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0xb] (by decide +kernel)

private theorem part77 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x4] (by decide +kernel)

private theorem part78 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 3 [0x440] (by decide +kernel)

private theorem part79 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 3), (1, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0xb] (by decide +kernel)

private theorem part80 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 3), (1, 1), (3, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 9 [0x488442883] (by decide +kernel)

private theorem part81 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 3), (1, 1), (3, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 3 [0x440] (by decide +kernel)

private theorem part82 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 3), (1, 1), (3, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 19 [0x4443444420444432, 0x444] (by decide +kernel)

private theorem part83 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 3), (1, 1), (3, 3), (2, 0), (3, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 5 [0x44443] (by decide +kernel)

private theorem part84 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 3), (1, 1), (3, 3), (2, 0), (3, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 13 [0x4444244444433] (by decide +kernel)

private theorem part85 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 3), (1, 1), (3, 3), (2, 0), (3, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 7 [0x4444403] (by decide +kernel)

private theorem part86 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 3), (1, 1), (3, 3), (2, 0), (3, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 5 [0xb4443] (by decide +kernel)

private theorem part87 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 3), (1, 1), (3, 3), (2, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 5 [0x44400] (by decide +kernel)

private theorem part88 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 3), (1, 1), (3, 3), (2, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x4] (by decide +kernel)

private theorem part89 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 3), (1, 1), (3, 3), (2, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 5 [0x44443] (by decide +kernel)

private theorem part90 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 3), (1, 2), (3, 0)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x4] (by decide +kernel)

private theorem part91 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 3), (1, 2), (3, 1)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x4] (by decide +kernel)

private theorem part92 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 3), (1, 2), (3, 2)]) :=
  DiskMomentReplay.replay_sound .g6 _ 15 [0x444444420444432] (by decide +kernel)

private theorem part93 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 3), (1, 2), (3, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 23 [0x4442244444144343, 0x4444404] (by decide +kernel)

private theorem part94 : StrictOnBlock .g6 (boxAt [(1, 2), (2, 3), (1, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0xb] (by decide +kernel)

private theorem part95 : StrictOnBlock .g6 (boxAt [(1, 3)]) :=
  DiskMomentReplay.replay_sound .g6 _ 1 [0x6] (by decide +kernel)

private theorem lower : StrictOnBlock .g6 (SecondMomentReplay.checkedRoot shardRoot (43 / 32)) :=
  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt []) 1
    part0
    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 1)]) 2
      (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 1), (2, 0)]) 3
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 1), (2, 0), (3, 0)]) 1
          part1
          part2
          part3
          part4)
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 1), (2, 0), (3, 1)]) 1
          part5
          part6
          (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 1), (2, 0), (3, 1), (1, 2)])
            part7
            part8)
          part9)
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 1), (2, 0), (3, 2)]) 1
          part10
          part11
          (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 1), (2, 0), (3, 2), (1, 2)])
            part12
            part13)
          part14)
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 1), (2, 0), (3, 3)]) 1
          part15
          part16
          (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 1), (2, 0), (3, 3), (1, 2)]) 2
            part17
            part18
            part19
            (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 1), (2, 0), (3, 3), (1, 2), (2, 3)])
              part20
              part21))
          part22))
      part23
      part24
      (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 1), (2, 3)]) 3
        part25
        part26
        part27
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 1), (2, 3), (3, 3)]) 1
          part28
          part29
          (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 1), (2, 3), (3, 3), (1, 2)])
            part30
            part31)
          part32)))
    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2)]) 2
      (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (2, 0)]) 1
        part33
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (2, 0), (1, 1)]) 3
          part34
          (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (2, 0), (1, 1), (3, 1)])
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (2, 0), (1, 1), (3, 1), (0, 0)]) 2
              part35
              part36
              part37
              part38)
            part39)
          (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (2, 0), (1, 1), (3, 2)])
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (2, 0), (1, 1), (3, 2), (0, 0)]) 2
              part40
              part41
              part42
              part43)
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (2, 0), (1, 1), (3, 2), (0, 1)]) 2
              part44
              part45
              part46
              part47))
          (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (2, 0), (1, 1), (3, 3)])
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (2, 0), (1, 1), (3, 3), (0, 0)]) 2
              part48
              part49
              part50
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (2, 0), (1, 1), (3, 3), (0, 0), (2, 3)]) 3
                part51
                part52
                part53
                part54))
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (2, 0), (1, 1), (3, 3), (0, 1)]) 2
              part55
              part56
              part57
              part58)))
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (2, 0), (1, 2)]) 3
          part59
          (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (2, 0), (1, 2), (3, 1)])
            part60
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (2, 0), (1, 2), (3, 1), (0, 1)]) 2
              part61
              part62
              part63
              part64))
          (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (2, 0), (1, 2), (3, 2)]) 2
            part65
            part66
            part67
            part68)
          (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (2, 0), (1, 2), (3, 3)]) 3
            part69
            part70
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (2, 0), (1, 2), (3, 3), (3, 2)]) 3
              part71
              part72
              part73
              part74)
            part75))
        part76)
      part77
      part78
      (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (2, 3)]) 1
        part79
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (2, 3), (1, 1)]) 3
          part80
          part81
          part82
          (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (2, 3), (1, 1), (3, 3)]) 2
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (2, 3), (1, 1), (3, 3), (2, 0)]) 3
              part83
              part84
              part85
              part86)
            part87
            part88
            part89))
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (2, 3), (1, 2)]) 3
          part90
          part91
          part92
          part93)
        part94))
    part95)

theorem rootComparison : StrictOnBlock .g6 shardRoot :=
  SecondMomentReplay.full_root_sound (cutoff := 43 / 32)
    (fun q h => SecondMomentTail.energy_g6_gt_of_x q (by simpa only [Rat.cast_div, Rat.cast_ofNat] using h))
    lower

end FivePointEnergy.Tasks.G6.Batches.g6_root0_1032031.Root1032031
