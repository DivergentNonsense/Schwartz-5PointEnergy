module

public import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012031.Root1012031.Base
import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012031.Root1012031.Part00
import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012031.Root1012031.Part01
import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012031.Root1012031.Part02
import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012031.Root1012031.Part03
import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012031.Root1012031.Part04
import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012031.Root1012031.Part05
import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012031.Root1012031.Part06
import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012031.Root1012031.Part07
import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012031.Root1012031.Part08
import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012031.Root1012031.Part09
import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012031.Root1012031.Part10
import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012031.Root1012031.Part11
import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012031.Root1012031.Part12
import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012031.Root1012031.Part13
import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012031.Root1012031.Part14
import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012031.Root1012031.Part15
import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012031.Root1012031.Part16
import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012031.Root1012031.Part17
import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012031.Root1012031.Part18
import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012031.Root1012031.Part19
import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012031.Root1012031.Part20
import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012031.Root1012031.Part21
import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012031.Root1012031.Part22
import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012031.Root1012031.Part23
import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012031.Root1012031.Part24

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Batches.g3_root0_1012031.Root1012031

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open FivePointEnergy.Tasks.G6.PairBatches

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

private theorem lower : StrictOnBlock .g3 (SecondMomentReplay.checkedRoot shardRoot (13 / 8)) :=
  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt []) 1
    part0
    part1
    (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2)])
      (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0)]) 2
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0)]) 1
          part2
          part3
          (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2)]) 2
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 0)]) 3
              part4
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 0), (3, 1)]) 3
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 0), (3, 1), (3, 0)]) 2
                  part5
                  part6
                  part7
                  part8)
                part9
                part10
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 0), (3, 1), (3, 3)]) 3
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 0), (3, 1), (3, 3), (3, 0)]) 3
                    part11
                    part12
                    part13
                    part14)
                  part15
                  part16
                  part17))
              part18
              part19)
            (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 1)])
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 1), (0, 0)]) 2
                part20
                part21
                part22
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 1), (0, 0), (2, 3)]) 3
                  part23
                  part24
                  part25
                  part26))
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 1), (0, 1)]) 2
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 1), (0, 1), (2, 0)]) 3
                  part27
                  part28
                  part29
                  part30)
                part31
                part32
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 1), (0, 1), (2, 3)]) 3
                  part33
                  part34
                  part35
                  part36)))
            (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 2)])
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 2), (0, 0)]) 2
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 2), (0, 0), (2, 0)]) 1
                  part37
                  part38
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 2), (0, 0), (2, 0), (1, 2)]) 3
                    part39
                    part40
                    part41
                    part42)
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 2), (0, 0), (2, 0), (1, 3)]) 3
                    part43
                    part44
                    part45
                    part46))
                part47
                part48
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 2), (0, 0), (2, 3)]) 1
                  part49
                  part50
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 2), (0, 0), (2, 3), (1, 2)]) 3
                    part51
                    part52
                    part53
                    (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 2), (0, 0), (2, 3), (1, 2), (3, 3)])
                      part54
                      part55))
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 2), (0, 0), (2, 3), (1, 3)]) 3
                    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 2), (0, 0), (2, 3), (1, 3), (3, 0)]) 3
                      part56
                      part57
                      part58
                      part59)
                    part60
                    part61
                    (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 2), (0, 0), (2, 3), (1, 3), (3, 3)])
                      part62
                      part63))))
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 2), (0, 1)]) 2
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 2), (0, 1), (2, 0)]) 1
                  part64
                  part65
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 2), (0, 1), (2, 0), (1, 2)]) 3
                    part66
                    part67
                    part68
                    part69)
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 2), (0, 1), (2, 0), (1, 3)]) 3
                    part70
                    part71
                    part72
                    part73))
                part74
                part75
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 2), (0, 1), (2, 3)]) 1
                  part76
                  part77
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 2), (0, 1), (2, 3), (1, 2)]) 3
                    part78
                    part79
                    part80
                    part81)
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 2), (0, 1), (2, 3), (1, 3)]) 3
                    part82
                    part83
                    part84
                    (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 2), (0, 1), (2, 3), (1, 3), (3, 3)])
                      part85
                      part86)))))
            (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3)])
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 0)]) 2
                part87
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 0), (2, 1)]) 3
                  part88
                  part89
                  part90
                  part91)
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 0), (2, 2)]) 1
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 0), (2, 2), (1, 0)]) 3
                    part92
                    part93
                    part94
                    part95)
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 0), (2, 2), (1, 1)]) 3
                    part96
                    part97
                    part98
                    part99)
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 0), (2, 2), (1, 2)]) 3
                    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 0), (2, 2), (1, 2), (3, 0)]) 3
                      part100
                      part101
                      part102
                      part103)
                    part104
                    part105
                    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 0), (2, 2), (1, 2), (3, 3)]) 2
                      part106
                      part107
                      part108
                      (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 0), (2, 2), (1, 2), (3, 3), (2, 3)]) 3
                        part109
                        part110
                        part111
                        part112)))
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 0), (2, 2), (1, 3)]) 3
                    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 0), (2, 2), (1, 3), (3, 0)]) 3
                      part113
                      part114
                      part115
                      part116)
                    part117
                    part118
                    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 0), (2, 2), (1, 3), (3, 3)]) 2
                      part119
                      (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 0), (2, 2), (1, 3), (3, 3), (2, 1)])
                        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 0), (2, 2), (1, 3), (3, 3), (2, 1), (0, 0)]) 1
                          part120
                          part121
                          part122
                          part123)
                        part124)
                      part125
                      (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 0), (2, 2), (1, 3), (3, 3), (2, 3)]) 3
                        part126
                        part127
                        part128
                        part129))))
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 0), (2, 3)]) 1
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 0), (2, 3), (1, 0)]) 3
                    part130
                    part131
                    part132
                    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 0), (2, 3), (1, 0), (3, 3)]) 2
                      part133
                      part134
                      part135
                      part136))
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 0), (2, 3), (1, 1)]) 3
                    part137
                    part138
                    part139
                    (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 0), (2, 3), (1, 1), (3, 3)])
                      part140
                      (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 0), (2, 3), (1, 1), (3, 3), (0, 1)]) 2
                        part141
                        part142
                        part143
                        part144)))
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 0), (2, 3), (1, 2)]) 3
                    part145
                    part146
                    part147
                    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 0), (2, 3), (1, 2), (3, 3)]) 2
                      part148
                      part149
                      (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 0), (2, 3), (1, 2), (3, 3), (2, 2)]) 3
                        part150
                        part151
                        part152
                        part153)
                      part154))
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 0), (2, 3), (1, 3)]) 3
                    part155
                    part156
                    part157
                    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 0), (2, 3), (1, 3), (3, 3)]) 2
                      part158
                      part159
                      (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 0), (2, 3), (1, 3), (3, 3), (2, 2)]) 3
                        part160
                        part161
                        part162
                        part163)
                      part164))))
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 1)]) 1
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 1), (1, 0)]) 2
                  part165
                  part166
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 1), (1, 0), (2, 2)]) 3
                    part167
                    part168
                    part169
                    part170)
                  part171)
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 1), (1, 1)]) 2
                  part172
                  part173
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 1), (1, 1), (2, 2)]) 3
                    part174
                    part175
                    part176
                    part177)
                  part178)
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 1), (1, 2)]) 2
                  part179
                  part180
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 1), (1, 2), (2, 2)]) 3
                    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 1), (1, 2), (2, 2), (3, 0)]) 3
                      part181
                      part182
                      part183
                      part184)
                    part185
                    part186
                    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 1), (1, 2), (2, 2), (3, 3)]) 2
                      part187
                      part188
                      part189
                      part190))
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 1), (1, 2), (2, 3)]) 3
                    part191
                    part192
                    part193
                    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 1), (1, 2), (2, 3), (3, 3)]) 2
                      part194
                      part195
                      part196
                      part197)))
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 1), (1, 3)]) 2
                  part198
                  part199
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 1), (1, 3), (2, 2)]) 3
                    part200
                    part201
                    part202
                    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 1), (1, 3), (2, 2), (3, 3)]) 2
                      part203
                      part204
                      part205
                      part206))
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 1), (1, 3), (2, 3)]) 3
                    part207
                    part208
                    part209
                    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 1), (1, 3), (2, 3), (3, 3)]) 2
                      part210
                      part211
                      part212
                      part213))))))
          (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3)]) 2
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 0)]) 3
              part214
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 0), (3, 1)]) 3
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 0), (3, 1), (3, 0)]) 2
                  part215
                  part216
                  part217
                  part218)
                part219
                part220
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 0), (3, 1), (3, 3)]) 3
                  part221
                  part222
                  part223
                  part224))
              part225
              part226)
            (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 1)])
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 1), (0, 0)]) 2
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 1), (0, 0), (2, 0)]) 1
                  part227
                  part228
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 1), (0, 0), (2, 0), (1, 2)]) 3
                    part229
                    part230
                    part231
                    part232)
                  part233)
                part234
                part235
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 1), (0, 0), (2, 3)]) 1
                  part236
                  part237
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 1), (0, 0), (2, 3), (1, 2)]) 3
                    part238
                    part239
                    part240
                    part241)
                  part242))
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 1), (0, 1)]) 2
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 1), (0, 1), (2, 0)]) 3
                  part243
                  part244
                  part245
                  part246)
                part247
                part248
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 1), (0, 1), (2, 3)]) 3
                  part249
                  part250
                  part251
                  part252)))
            (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 2)])
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 2), (0, 0)]) 1
                part253
                part254
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 2), (0, 0), (1, 2)]) 2
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 2), (0, 0), (1, 2), (2, 0)]) 3
                    part255
                    part256
                    part257
                    part258)
                  part259
                  part260
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 2), (0, 0), (1, 2), (2, 3)]) 3
                    part261
                    part262
                    part263
                    part264))
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 2), (0, 0), (1, 3)]) 2
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 2), (0, 0), (1, 3), (2, 0)]) 3
                    part265
                    part266
                    part267
                    part268)
                  part269
                  part270
                  part271))
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 2), (0, 1)]) 2
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 2), (0, 1), (2, 0)]) 1
                  part272
                  part273
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 2), (0, 1), (2, 0), (1, 2)]) 3
                    part274
                    part275
                    part276
                    part277)
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 2), (0, 1), (2, 0), (1, 3)]) 3
                    part278
                    part279
                    part280
                    part281))
                part282
                part283
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 2), (0, 1), (2, 3)]) 1
                  part284
                  part285
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 2), (0, 1), (2, 3), (1, 2)]) 3
                    part286
                    part287
                    part288
                    part289)
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 2), (0, 1), (2, 3), (1, 3)]) 3
                    part290
                    part291
                    part292
                    part293))))
            (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3)])
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 0)]) 1
                part294
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 0), (1, 1)]) 2
                  part295
                  part296
                  part297
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 0), (1, 1), (2, 3)]) 3
                    part298
                    part299
                    part300
                    part301))
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 0), (1, 2)]) 2
                  part302
                  part303
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 0), (1, 2), (2, 2)]) 3
                    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 0), (1, 2), (2, 2), (3, 0)]) 3
                      part304
                      part305
                      part306
                      part307)
                    part308
                    part309
                    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 0), (1, 2), (2, 2), (3, 3)]) 2
                      part310
                      (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 0), (1, 2), (2, 2), (3, 3), (2, 1)])
                        part311
                        part312)
                      part313
                      (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 0), (1, 2), (2, 2), (3, 3), (2, 3)]) 3
                        part314
                        part315
                        part316
                        part317)))
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 0), (1, 2), (2, 3)]) 3
                    part318
                    part319
                    part320
                    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 0), (1, 2), (2, 3), (3, 3)]) 2
                      part321
                      part322
                      (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 0), (1, 2), (2, 3), (3, 3), (2, 2)]) 3
                        part323
                        part324
                        part325
                        part326)
                      part327)))
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 0), (1, 3)]) 2
                  part328
                  part329
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 0), (1, 3), (2, 2)]) 3
                    part330
                    part331
                    part332
                    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 0), (1, 3), (2, 2), (3, 3)]) 2
                      part333
                      part334
                      part335
                      part336))
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 0), (1, 3), (2, 3)]) 3
                    part337
                    part338
                    part339
                    part340)))
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 1)]) 2
                part341
                part342
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 1), (2, 2)]) 1
                  part343
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 1), (2, 2), (1, 1)]) 3
                    part344
                    part345
                    part346
                    part347)
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 1), (2, 2), (1, 2)]) 3
                    part348
                    part349
                    part350
                    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 1), (2, 2), (1, 2), (3, 3)]) 2
                      part351
                      part352
                      part353
                      part354))
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 1), (2, 2), (1, 3)]) 3
                    part355
                    part356
                    part357
                    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 1), (2, 2), (1, 3), (3, 3)]) 2
                      part358
                      part359
                      part360
                      part361)))
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 1), (2, 3)]) 1
                  part362
                  part363
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 1), (2, 3), (1, 2)]) 3
                    part364
                    part365
                    part366
                    part367)
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 1), (2, 3), (1, 3)]) 3
                    part368
                    part369
                    part370
                    part371))))))
        part372
        part373
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3)]) 1
          part374
          part375
          (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2)]) 2
            (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0)])
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 0)]) 1
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 0), (1, 0)]) 2
                  part376
                  part377
                  part378
                  part379)
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 0), (1, 1)]) 2
                  part380
                  part381
                  part382
                  part383)
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 0), (1, 2)]) 2
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 0), (1, 2), (2, 0)]) 3
                    part384
                    part385
                    part386
                    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 0), (1, 2), (2, 0), (3, 3)]) 3
                      part387
                      part388
                      part389
                      part390))
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 0), (1, 2), (2, 1)]) 3
                    part391
                    part392
                    part393
                    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 0), (1, 2), (2, 1), (3, 3)]) 3
                      part394
                      part395
                      part396
                      part397))
                  part398
                  part399)
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 0), (1, 3)]) 2
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 0), (1, 3), (2, 0)]) 3
                    part400
                    part401
                    part402
                    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 0), (1, 3), (2, 0), (3, 3)]) 3
                      part403
                      part404
                      part405
                      part406))
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 0), (1, 3), (2, 1)]) 3
                    part407
                    part408
                    part409
                    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 0), (1, 3), (2, 1), (3, 3)]) 3
                      part410
                      part411
                      part412
                      part413))
                  part414
                  part415))
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 1)]) 1
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 1), (1, 0)]) 2
                  part416
                  part417
                  part418
                  part419)
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 1), (1, 1)]) 2
                  part420
                  part421
                  part422
                  part423)
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 1), (1, 2)]) 2
                  part424
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 1), (1, 2), (2, 1)]) 3
                    part425
                    part426
                    part427
                    part428)
                  part429
                  part430)
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 1), (1, 3)]) 2
                  part431
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 1), (1, 3), (2, 1)]) 3
                    part432
                    part433
                    part434
                    part435)
                  part436
                  part437)))
            (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 1)])
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 1), (0, 0)]) 2
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 1), (0, 0), (2, 0)]) 1
                  part438
                  part439
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 1), (0, 0), (2, 0), (1, 2)]) 3
                    part440
                    part441
                    part442
                    part443)
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 1), (0, 0), (2, 0), (1, 3)]) 3
                    part444
                    part445
                    part446
                    (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 1), (0, 0), (2, 0), (1, 3), (3, 3)])
                      part447
                      part448)))
                part449
                part450
                part451)
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 1), (0, 1)]) 2
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 1), (0, 1), (2, 0)]) 1
                  part452
                  part453
                  part454
                  part455)
                part456
                part457
                part458))
            part459
            part460)
          (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 3)]) 2
            (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 3), (2, 0)])
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 3), (2, 0), (0, 0)]) 1
                part461
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 3), (2, 0), (0, 0), (1, 1)]) 2
                  part462
                  part463
                  part464
                  part465)
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 3), (2, 0), (0, 0), (1, 2)]) 2
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 3), (2, 0), (0, 0), (1, 2), (2, 0)]) 3
                    part466
                    part467
                    part468
                    part469)
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 3), (2, 0), (0, 0), (1, 2), (2, 1)]) 3
                    part470
                    part471
                    part472
                    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 3), (2, 0), (0, 0), (1, 2), (2, 1), (3, 3)]) 3
                      part473
                      part474
                      part475
                      part476))
                  part477
                  part478)
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 3), (2, 0), (0, 0), (1, 3)]) 2
                  part479
                  part480
                  part481
                  part482))
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 3), (2, 0), (0, 1)]) 1
                part483
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 3), (2, 0), (0, 1), (1, 1)]) 2
                  part484
                  part485
                  part486
                  part487)
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 3), (2, 0), (0, 1), (1, 2)]) 2
                  part488
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 3), (2, 0), (0, 1), (1, 2), (2, 1)]) 3
                    part489
                    part490
                    part491
                    part492)
                  part493
                  part494)
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 3), (2, 0), (0, 1), (1, 3)]) 2
                  part495
                  part496
                  part497
                  part498)))
            (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 3), (2, 1)])
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 3), (2, 1), (0, 0)]) 1
                part499
                part500
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 3), (2, 1), (0, 0), (1, 2)]) 2
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 3), (2, 1), (0, 0), (1, 2), (2, 0)]) 3
                    part501
                    part502
                    part503
                    part504)
                  part505
                  part506
                  part507)
                part508)
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 3), (2, 1), (0, 1)]) 2
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 3), (2, 1), (0, 1), (2, 0)]) 1
                  part509
                  part510
                  part511
                  part512)
                part513
                part514
                part515))
            part516
            part517)))
      (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1)]) 1
        part518
        part519
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2)]) 2
          (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0)])
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 0)]) 2
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 0), (2, 0)]) 3
                part520
                part521
                part522
                part523)
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 0), (2, 1)]) 2
                part524
                part525
                part526
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 0), (2, 1), (2, 3)]) 3
                  part527
                  part528
                  part529
                  part530))
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 0), (2, 2)]) 2
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 0), (2, 2), (2, 0)]) 1
                  part531
                  part532
                  part533
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 0), (2, 2), (2, 0), (1, 3)]) 3
                    part534
                    part535
                    part536
                    part537))
                part538
                part539
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 0), (2, 2), (2, 3)]) 1
                  part540
                  part541
                  part542
                  part543))
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 0), (2, 3)]) 1
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 0), (2, 3), (1, 0)]) 2
                  part544
                  part545
                  part546
                  part547)
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 0), (2, 3), (1, 1)]) 2
                  part548
                  part549
                  part550
                  part551)
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 0), (2, 3), (1, 2)]) 2
                  part552
                  part553
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 0), (2, 3), (1, 2), (2, 2)]) 3
                    part554
                    part555
                    part556
                    part557)
                  part558)
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 0), (2, 3), (1, 3)]) 2
                  part559
                  part560
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 0), (2, 3), (1, 3), (2, 2)]) 3
                    part561
                    part562
                    part563
                    part564)
                  part565)))
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 1)]) 1
              part566
              part567
              part568
              part569))
          part570
          part571
          (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 3)])
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 3), (0, 0)]) 2
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 3), (0, 0), (2, 0)]) 1
                part572
                part573
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 3), (0, 0), (2, 0), (1, 2)]) 2
                  part574
                  part575
                  part576
                  part577)
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 3), (0, 0), (2, 0), (1, 3)]) 2
                  part578
                  part579
                  part580
                  part581))
              part582
              part583
              part584)
            part585))
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3)]) 2
          (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 0)])
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 0), (0, 0)]) 2
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 0), (0, 0), (2, 0)]) 3
                part586
                part587
                part588
                part589)
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 0), (0, 0), (2, 1)]) 2
                part590
                part591
                part592
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 0), (0, 0), (2, 1), (2, 3)]) 3
                  part593
                  part594
                  part595
                  part596))
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 0), (0, 0), (2, 2)]) 2
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 0), (0, 0), (2, 2), (2, 0)]) 1
                  part597
                  part598
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 0), (0, 0), (2, 2), (2, 0), (1, 2)]) 3
                    part599
                    part600
                    part601
                    part602)
                  part603)
                part604
                part605
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 0), (0, 0), (2, 2), (2, 3)]) 1
                  part606
                  part607
                  part608
                  part609))
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 0), (0, 0), (2, 3)]) 1
                part610
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 0), (0, 0), (2, 3), (1, 1)]) 2
                  part611
                  part612
                  part613
                  part614)
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 0), (0, 0), (2, 3), (1, 2)]) 2
                  part615
                  part616
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 0), (0, 0), (2, 3), (1, 2), (2, 2)]) 3
                    part617
                    part618
                    part619
                    part620)
                  part621)
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 0), (0, 0), (2, 3), (1, 3)]) 2
                  part622
                  part623
                  part624
                  part625)))
            part626)
          part627
          part628
          (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 3)])
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 3), (0, 0)]) 2
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 3), (0, 0), (2, 0)]) 1
                part629
                part630
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 3), (0, 0), (2, 0), (1, 2)]) 2
                  part631
                  part632
                  part633
                  part634)
                part635)
              part636
              part637
              part638)
            part639))))
    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3)]) 1
      part640
      part641
      (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 3), (1, 2)])
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 2), (0, 0)]) 2
          (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 2), (0, 0), (2, 0)]) 2
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 2), (0, 0), (2, 0), (2, 0)]) 3
              part642
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 2), (0, 0), (2, 0), (2, 0), (3, 1)]) 3
                part643
                part644
                part645
                part646)
              part647
              part648)
            (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 3), (1, 2), (0, 0), (2, 0), (2, 1)])
              part649
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 2), (0, 0), (2, 0), (2, 1), (0, 1)]) 2
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 2), (0, 0), (2, 0), (2, 1), (0, 1), (2, 0)]) 3
                  part650
                  part651
                  part652
                  part653)
                part654
                part655
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 2), (0, 0), (2, 0), (2, 1), (0, 1), (2, 3)]) 3
                  part656
                  part657
                  part658
                  part659)))
            (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 3), (1, 2), (0, 0), (2, 0), (2, 2)])
              part660
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 2), (0, 0), (2, 0), (2, 2), (0, 1)]) 2
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 2), (0, 0), (2, 0), (2, 2), (0, 1), (2, 0)]) 1
                  part661
                  part662
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 2), (0, 0), (2, 0), (2, 2), (0, 1), (2, 0), (1, 2)]) 3
                    part663
                    part664
                    part665
                    part666)
                  part667)
                part668
                part669
                part670))
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 2), (0, 0), (2, 0), (2, 3)]) 1
              part671
              part672
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 2), (0, 0), (2, 0), (2, 3), (1, 2)]) 2
                part673
                part674
                (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 3), (1, 2), (0, 0), (2, 0), (2, 3), (1, 2), (2, 2)])
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 2), (0, 0), (2, 0), (2, 3), (1, 2), (2, 2), (0, 0)]) 3
                    part675
                    part676
                    part677
                    part678)
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 2), (0, 0), (2, 0), (2, 3), (1, 2), (2, 2), (0, 1)]) 3
                    part679
                    part680
                    part681
                    part682))
                (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 3), (1, 2), (0, 0), (2, 0), (2, 3), (1, 2), (2, 3)])
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 2), (0, 0), (2, 0), (2, 3), (1, 2), (2, 3), (0, 0)]) 3
                    part683
                    part684
                    part685
                    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 2), (0, 0), (2, 0), (2, 3), (1, 2), (2, 3), (0, 0), (3, 3)]) 2
                      part686
                      part687
                      part688
                      part689))
                  part690))
              (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 3), (1, 2), (0, 0), (2, 0), (2, 3), (1, 3)])
                part691
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 2), (0, 0), (2, 0), (2, 3), (1, 3), (0, 1)]) 2
                  part692
                  part693
                  part694
                  part695))))
          part696
          part697
          (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 2), (0, 0), (2, 3)]) 2
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 2), (0, 0), (2, 3), (2, 0)]) 1
              part698
              part699
              (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 3), (1, 2), (0, 0), (2, 3), (2, 0), (1, 2)])
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 2), (0, 0), (2, 3), (2, 0), (1, 2), (0, 0)]) 2
                  part700
                  part701
                  part702
                  part703)
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 2), (0, 0), (2, 3), (2, 0), (1, 2), (0, 1)]) 2
                  part704
                  part705
                  part706
                  part707))
              part708)
            (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 3), (1, 2), (0, 0), (2, 3), (2, 1)])
              part709
              part710)
            part711
            part712))
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 2), (0, 1)]) 2
          (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 3), (1, 2), (0, 1), (2, 0)])
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 2), (0, 1), (2, 0), (0, 0)]) 1
              part713
              part714
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 2), (0, 1), (2, 0), (0, 0), (1, 2)]) 2
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 2), (0, 1), (2, 0), (0, 0), (1, 2), (2, 0)]) 3
                  part715
                  part716
                  part717
                  part718)
                part719
                part720
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 2), (0, 1), (2, 0), (0, 0), (1, 2), (2, 3)]) 2
                  part721
                  part722
                  part723
                  part724))
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 2), (0, 1), (2, 0), (0, 0), (1, 3)]) 2
                part725
                part726
                part727
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 2), (0, 1), (2, 0), (0, 0), (1, 3), (2, 3)]) 2
                  part728
                  part729
                  part730
                  part731)))
            part732)
          part733
          part734
          (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 3), (1, 2), (0, 1), (2, 3)])
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 2), (0, 1), (2, 3), (0, 0)]) 2
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 2), (0, 1), (2, 3), (0, 0), (2, 0)]) 1
                part735
                part736
                part737
                part738)
              part739
              part740
              part741)
            part742)))
      (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 3), (1, 3)])
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 3), (0, 0)]) 1
          part743
          part744
          (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 3), (1, 3), (0, 0), (1, 2)])
            part745
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 3), (0, 0), (1, 2), (0, 1)]) 2
              part746
              part747
              part748
              part749))
          part750)
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 3), (0, 1)]) 2
          part751
          part752
          part753
          part754))))

theorem rootComparison : StrictOnBlock .g3 shardRoot :=
  SecondMomentReplay.full_root_sound (cutoff := 13 / 8)
    (fun q h => SecondMomentTail.energy_g3_gt_of_x q (by simpa only [Rat.cast_div, Rat.cast_ofNat] using h))
    lower

end FivePointEnergy.Tasks.G6.Batches.g3_root0_1012031.Root1012031
