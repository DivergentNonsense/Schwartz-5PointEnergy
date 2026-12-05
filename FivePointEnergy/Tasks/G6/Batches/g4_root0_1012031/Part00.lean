module

public import FivePointEnergy.Tasks.G6.Batches.g4_root0_1012031.Setup

public section

namespace FivePointEnergy.Tasks.G6.Batches.g4_root0_1012031

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open FivePointEnergy.Tasks.G6.PairBatches

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem part0 : StrictOnBlock .g4 (subBox [(1, 0)]) :=
  QuarticBelow.replay_sound _ 1 [0x7] (by decide +kernel)

theorem part1 : StrictOnBlock .g4 (subBox [(1, 1)]) :=
  QuarticBelow.replay_sound _ 1 [0x7] (by decide +kernel)

theorem part2 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 0), (0, 0)]) :=
  QuarticBelow.replay_sound _ 1 [0x6] (by decide +kernel)

theorem part3 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 0), (0, 1), (1, 0)]) :=
  QuarticBelow.replay_sound _ 1 [0x6] (by decide +kernel)

theorem part4 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 0), (0, 1), (1, 1)]) :=
  QuarticBelow.replay_sound _ 1 [0x6] (by decide +kernel)

theorem part5 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 0), (0, 1), (1, 2), (2, 0)]) :=
  QuarticBelow.replay_sound _ 33 [0x6055555595353533, 0x5555953539609993, 0x5] (by decide +kernel)

theorem part6 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 0), (0, 1), (1, 2), (2, 1)]) :=
  QuarticBelow.replay_sound _ 1 [0x9] (by decide +kernel)

theorem part7 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 0), (0, 1), (1, 2), (2, 2)]) :=
  QuarticBelow.replay_sound _ 1 [0x9] (by decide +kernel)

theorem part8 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 0), (0, 1), (1, 2), (2, 3), (2, 0)]) :=
  QuarticBelow.replay_sound _ 17 [0x5595395555853533, 0x5] (by decide +kernel)

theorem part9 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 0), (0, 1), (1, 2), (2, 3), (2, 1)]) :=
  QuarticBelow.replay_sound _ 21 [0x3999935555853533, 0x55595] (by decide +kernel)

theorem part10 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 0), (0, 1), (1, 2), (2, 3), (2, 2)]) :=
  QuarticBelow.replay_sound _ 17 [0x6099993998839603, 0x9] (by decide +kernel)

theorem part11 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 0), (0, 1), (1, 2), (2, 3), (2, 3)]) :=
  QuarticBelow.replay_sound _ 25 [0x9883960995528833, 0x995526099] (by decide +kernel)

theorem part12 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 0), (0, 1), (1, 3), (2, 0)]) :=
  QuarticBelow.replay_sound _ 23 [0x9606615555953533, 0x5559536] (by decide +kernel)

theorem part13 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 0), (0, 1), (1, 3), (2, 1)]) :=
  QuarticBelow.replay_sound _ 1 [0x9] (by decide +kernel)

theorem part14 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 0), (0, 1), (1, 3), (2, 2)]) :=
  QuarticBelow.replay_sound _ 1 [0x9] (by decide +kernel)

theorem part15 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 0), (0, 1), (1, 3), (2, 3), (2, 0)]) :=
  QuarticBelow.replay_sound _ 13 [0x5559539559533] (by decide +kernel)

theorem part16 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 0), (0, 1), (1, 3), (2, 3), (2, 1)]) :=
  QuarticBelow.replay_sound _ 17 [0x5595399993559533, 0x5] (by decide +kernel)

theorem part17 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 0), (0, 1), (1, 3), (2, 3), (2, 2)]) :=
  QuarticBelow.replay_sound _ 21 [0x6199988369606613, 0x69606] (by decide +kernel)

theorem part18 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 0), (0, 1), (1, 3), (2, 3), (2, 3)]) :=
  QuarticBelow.replay_sound _ 25 [0x6696066198836613, 0x696066199] (by decide +kernel)

theorem part19 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 1), (0, 0)]) :=
  QuarticBelow.replay_sound _ 1 [0x6] (by decide +kernel)

theorem part20 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 1), (0, 1), (1, 0)]) :=
  QuarticBelow.replay_sound _ 1 [0x6] (by decide +kernel)

theorem part21 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 1), (0, 1), (1, 1)]) :=
  QuarticBelow.replay_sound _ 1 [0x6] (by decide +kernel)

theorem part22 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 1), (0, 1), (1, 2), (2, 0)]) :=
  QuarticBelow.replay_sound _ 19 [0x9539605555953533, 0x555] (by decide +kernel)

theorem part23 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 1), (0, 1), (1, 2), (2, 1)]) :=
  QuarticBelow.replay_sound _ 1 [0x9] (by decide +kernel)

theorem part24 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 1), (0, 1), (1, 2), (2, 2)]) :=
  QuarticBelow.replay_sound _ 1 [0x9] (by decide +kernel)

theorem part25 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 1), (0, 1), (1, 2), (2, 3)]) :=
  QuarticBelow.replay_sound _ 61 [0x5953955558535332, 0x9993555585353355, 0x9988396035559539, 0x9609996039609] (by decide +kernel)

theorem part26 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 1), (0, 1), (1, 3), (2, 0)]) :=
  QuarticBelow.replay_sound _ 35 [0x6055555595353533, 0x5595353996619993, 0x555] (by decide +kernel)

theorem part27 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 1), (0, 1), (1, 3), (2, 1)]) :=
  QuarticBelow.replay_sound _ 1 [0x9] (by decide +kernel)

theorem part28 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 1), (0, 1), (1, 3), (2, 2)]) :=
  QuarticBelow.replay_sound _ 1 [0x9] (by decide +kernel)

theorem part29 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 1), (0, 1), (1, 3), (2, 3), (2, 0)]) :=
  QuarticBelow.replay_sound _ 17 [0x5595395555853533, 0x5] (by decide +kernel)

theorem part30 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 1), (0, 1), (1, 3), (2, 3), (2, 1)]) :=
  QuarticBelow.replay_sound _ 21 [0x3999935555853533, 0x55595] (by decide +kernel)

theorem part31 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 1), (0, 1), (1, 3), (2, 3), (2, 2)]) :=
  QuarticBelow.replay_sound _ 17 [0x6099993998839603, 0x9] (by decide +kernel)

theorem part32 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 1), (0, 1), (1, 3), (2, 3), (2, 3)]) :=
  QuarticBelow.replay_sound _ 21 [0x6099988399883603, 0x99552] (by decide +kernel)

theorem part33 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 2), (2, 0), (3, 0)]) :=
  QuarticBelow.replay_sound _ 31 [0x8899253092535353, 0x555555885595355] (by decide +kernel)

theorem part34 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 2), (2, 0), (3, 1), (3, 0), (2, 0)]) :=
  QuarticBelow.replay_sound _ 5 [0x99993] (by decide +kernel)

theorem part35 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 2), (2, 0), (3, 1), (3, 0), (2, 1)]) :=
  QuarticBelow.replay_sound _ 51 [0x2999992999099203, 0x9099099993209999, 0x9939999392999939, 0x999] (by decide +kernel)

theorem part36 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 2), (2, 0), (3, 1), (3, 0), (2, 2), (3, 0)]) :=
  QuarticBelow.replay_sound _ 19 [0x9099088399098832, 0x889] (by decide +kernel)

theorem part37 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 2), (2, 0), (3, 1), (3, 0), (2, 2), (3, 1)]) :=
  QuarticBelow.replay_sound _ 5 [0x88992] (by decide +kernel)

theorem part38 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 2), (2, 0), (3, 1), (3, 0), (2, 2), (3, 2)]) :=
  QuarticBelow.replay_sound _ 5 [0x99992] (by decide +kernel)

theorem part39 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 2), (2, 0), (3, 1), (3, 0), (2, 2), (3, 3)]) :=
  QuarticBelow.replay_sound _ 39 [0x9923999939999320, 0x9993929999399988, 0x9999939] (by decide +kernel)

theorem part40 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 2), (2, 0), (3, 1), (3, 0), (2, 3)]) :=
  QuarticBelow.replay_sound _ 5 [0x99993] (by decide +kernel)

theorem part41 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 2), (2, 0), (3, 1), (3, 1)]) :=
  QuarticBelow.replay_sound _ 1 [0x9] (by decide +kernel)

theorem part42 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 2), (2, 0), (3, 1), (3, 2)]) :=
  QuarticBelow.replay_sound _ 13 [0x9999992999392] (by decide +kernel)

theorem part43 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 2), (2, 0), (3, 1), (3, 3), (3, 0)]) :=
  QuarticBelow.replay_sound _ 53 [0x2999099099029253, 0x9253092999909909, 0x990925595355999, 0x59999] (by decide +kernel)

theorem part44 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 2), (2, 0), (3, 1), (3, 3), (3, 1)]) :=
  QuarticBelow.replay_sound _ 21 [0x9939299909909292, 0x99999] (by decide +kernel)

theorem part45 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 2), (2, 0), (3, 1), (3, 3), (3, 2)]) :=
  QuarticBelow.replay_sound _ 33 [0x9299909909902923, 0x5999999092929999, 0x5] (by decide +kernel)

theorem part46 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 2), (2, 0), (3, 1), (3, 3), (3, 3)]) :=
  QuarticBelow.replay_sound _ 1 [0x5] (by decide +kernel)

theorem part47 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 2), (2, 0), (3, 2)]) :=
  QuarticBelow.replay_sound _ 13 [0x5555559535353] (by decide +kernel)

theorem part48 : StrictOnBlock .g4 (subBox [(1, 2), (0, 0), (2, 0), (1, 2), (2, 0), (3, 3)]) :=
  QuarticBelow.replay_sound _ 1 [0x5] (by decide +kernel)

end FivePointEnergy.Tasks.G6.Batches.g4_root0_1012031
