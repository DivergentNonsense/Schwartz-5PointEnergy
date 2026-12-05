module

public import FivePointEnergy.Tasks.G6.Batches.g6_root0_1012031.Root1012031.Base
import FivePointEnergy.Tasks.G6.Batches.g6_root0_1012031.Root1012031.Part00
import FivePointEnergy.Tasks.G6.Batches.g6_root0_1012031.Root1012031.Part01
import FivePointEnergy.Tasks.G6.Batches.g6_root0_1012031.Root1012031.Part02
import FivePointEnergy.Tasks.G6.Batches.g6_root0_1012031.Root1012031.Part03
import FivePointEnergy.Tasks.G6.Batches.g6_root0_1012031.Root1012031.Part04
import FivePointEnergy.Tasks.G6.Batches.g6_root0_1012031.Root1012031.Part05
import FivePointEnergy.Tasks.G6.Batches.g6_root0_1012031.Root1012031.Part06
import FivePointEnergy.Tasks.G6.Batches.g6_root0_1012031.Root1012031.Part07
import FivePointEnergy.Tasks.G6.Batches.g6_root0_1012031.Root1012031.Part08
import FivePointEnergy.Tasks.G6.Batches.g6_root0_1012031.Root1012031.Part09
import FivePointEnergy.Tasks.G6.Batches.g6_root0_1012031.Root1012031.Part10

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Batches.g6_root0_1012031.Root1012031

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open FivePointEnergy.Tasks.G6.PairBatches

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

private theorem lower : StrictOnBlock .g6 (SecondMomentReplay.checkedRoot shardRoot (43 / 32)) :=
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
                part5
                part6
                part7
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 0), (3, 1), (3, 3)]) 3
                  part8
                  part9
                  part10
                  part11))
              part12
              part13)
            part14
            part15
            (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3)])
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 0)]) 2
                part16
                part17
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 0), (2, 2)]) 1
                  part18
                  part19
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 0), (2, 2), (1, 2)]) 3
                    part20
                    part21
                    part22
                    part23)
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 0), (2, 2), (1, 3)]) 3
                    part24
                    part25
                    part26
                    part27))
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 0), (2, 3)]) 1
                  part28
                  part29
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 0), (2, 3), (1, 2)]) 3
                    part30
                    part31
                    part32
                    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 0), (2, 3), (1, 2), (3, 3)]) 2
                      part33
                      part34
                      part35
                      part36))
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 0), (2, 3), (1, 3)]) 3
                    part37
                    part38
                    part39
                    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 0), (2, 3), (1, 3), (3, 3)]) 2
                      part40
                      part41
                      part42
                      part43))))
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 1)]) 1
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 1), (1, 0)]) 2
                  part44
                  part45
                  part46
                  part47)
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 1), (1, 1)]) 2
                  part48
                  part49
                  part50
                  part51)
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 1), (1, 2)]) 2
                  part52
                  part53
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 1), (1, 2), (2, 2)]) 3
                    part54
                    part55
                    part56
                    part57)
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 1), (1, 2), (2, 3)]) 3
                    part58
                    part59
                    part60
                    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 1), (1, 2), (2, 3), (3, 3)]) 2
                      part61
                      part62
                      part63
                      part64)))
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 1), (1, 3)]) 2
                  part65
                  part66
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 1), (1, 3), (2, 2)]) 3
                    part67
                    part68
                    part69
                    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 1), (1, 3), (2, 2), (3, 3)]) 2
                      part70
                      part71
                      part72
                      part73))
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 1), (1, 3), (2, 3)]) 3
                    part74
                    part75
                    part76
                    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 1), (1, 3), (2, 3), (3, 3)]) 2
                      part77
                      part78
                      part79
                      part80))))))
          (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3)]) 2
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 0)]) 3
              part81
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 0), (3, 1)]) 3
                part82
                part83
                part84
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 0), (3, 1), (3, 3)]) 3
                  part85
                  part86
                  part87
                  part88))
              part89
              part90)
            part91
            part92
            (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3)])
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 0)]) 1
                part93
                part94
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 0), (1, 2)]) 2
                  part95
                  part96
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 0), (1, 2), (2, 2)]) 3
                    part97
                    part98
                    part99
                    part100)
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 0), (1, 2), (2, 3)]) 3
                    part101
                    part102
                    part103
                    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 0), (1, 2), (2, 3), (3, 3)]) 2
                      part104
                      part105
                      part106
                      part107)))
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 0), (1, 3)]) 2
                  part108
                  part109
                  part110
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 0), (1, 3), (2, 3)]) 3
                    part111
                    part112
                    part113
                    part114)))
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 1)]) 2
                part115
                part116
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 1), (2, 2)]) 1
                  part117
                  part118
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 1), (2, 2), (1, 2)]) 3
                    part119
                    part120
                    part121
                    part122)
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 1), (2, 2), (1, 3)]) 3
                    part123
                    part124
                    part125
                    part126))
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 1), (2, 3)]) 1
                  part127
                  part128
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 1), (2, 3), (1, 2)]) 3
                    part129
                    part130
                    part131
                    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 1), (2, 3), (1, 2), (3, 3)]) 2
                      part132
                      part133
                      part134
                      part135))
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 1), (2, 3), (1, 3)]) 3
                    part136
                    part137
                    part138
                    part139))))))
        part140
        part141
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3)]) 1
          part142
          part143
          (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2)]) 2
            (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0)])
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 0)]) 1
                part144
                part145
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 0), (1, 2)]) 2
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 0), (1, 2), (2, 0)]) 3
                    part146
                    part147
                    part148
                    part149)
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 0), (1, 2), (2, 1)]) 3
                    part150
                    part151
                    part152
                    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 0), (1, 2), (2, 1), (3, 3)]) 3
                      part153
                      part154
                      part155
                      part156))
                  part157
                  part158)
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 0), (1, 3)]) 2
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 0), (1, 3), (2, 0)]) 3
                    part159
                    part160
                    part161
                    part162)
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 0), (1, 3), (2, 1)]) 3
                    part163
                    part164
                    part165
                    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 0), (1, 3), (2, 1), (3, 3)]) 3
                      part166
                      part167
                      part168
                      part169))
                  part170
                  part171))
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 1)]) 1
                part172
                part173
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 1), (1, 2)]) 2
                  part174
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 1), (1, 2), (2, 1)]) 3
                    part175
                    part176
                    part177
                    part178)
                  part179
                  part180)
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 1), (1, 3)]) 2
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 1), (1, 3), (2, 0)]) 3
                    part181
                    part182
                    part183
                    part184)
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 1), (1, 3), (2, 1)]) 3
                    part185
                    part186
                    part187
                    part188)
                  part189
                  part190)))
            part191
            part192
            part193)
          (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 3)]) 2
            (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 3), (2, 0)])
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 3), (2, 0), (0, 0)]) 1
                part194
                part195
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 3), (2, 0), (0, 0), (1, 2)]) 2
                  part196
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 3), (2, 0), (0, 0), (1, 2), (2, 1)]) 3
                    part197
                    part198
                    part199
                    part200)
                  part201
                  part202)
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 3), (2, 0), (0, 0), (1, 3)]) 2
                  part203
                  part204
                  part205
                  part206))
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 3), (2, 0), (0, 1)]) 1
                part207
                part208
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 3), (2, 0), (0, 1), (1, 2)]) 2
                  part209
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 3), (2, 0), (0, 1), (1, 2), (2, 1)]) 3
                    part210
                    part211
                    part212
                    part213)
                  part214
                  part215)
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 3), (2, 0), (0, 1), (1, 3)]) 2
                  part216
                  part217
                  part218
                  part219)))
            part220
            part221
            part222)))
      (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1)]) 1
        part223
        part224
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2)]) 2
          (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0)])
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 0)]) 2
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 0), (2, 0)]) 3
                part225
                part226
                part227
                part228)
              part229
              part230
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 0), (2, 3)]) 1
                part231
                part232
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 0), (2, 3), (1, 2)]) 2
                  part233
                  part234
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 0), (2, 3), (1, 2), (2, 2)]) 3
                    part235
                    part236
                    part237
                    part238)
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 0), (2, 3), (1, 2), (2, 3)]) 3
                    part239
                    part240
                    part241
                    part242))
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 0), (2, 3), (1, 3)]) 2
                  part243
                  part244
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 0), (2, 3), (1, 3), (2, 2)]) 3
                    part245
                    part246
                    part247
                    part248)
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 0), (2, 3), (1, 3), (2, 3)]) 3
                    part249
                    part250
                    part251
                    part252))))
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 1)]) 1
              part253
              part254
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 1), (1, 2)]) 2
                part255
                part256
                part257
                part258)
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 1), (1, 3)]) 2
                part259
                part260
                part261
                part262)))
          part263
          part264
          (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 3)])
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 3), (0, 0)]) 2
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 3), (0, 0), (2, 0)]) 1
                part265
                part266
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 3), (0, 0), (2, 0), (1, 2)]) 2
                  part267
                  part268
                  part269
                  part270)
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 3), (0, 0), (2, 0), (1, 3)]) 2
                  part271
                  part272
                  part273
                  part274))
              part275
              part276
              part277)
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 3), (0, 1)]) 2
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 3), (0, 1), (2, 0)]) 1
                part278
                part279
                part280
                part281)
              part282
              part283
              part284)))
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3)]) 2
          (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 0)])
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 0), (0, 0)]) 2
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 0), (0, 0), (2, 0)]) 3
                part285
                part286
                part287
                part288)
              part289
              part290
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 0), (0, 0), (2, 3)]) 1
                part291
                part292
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 0), (0, 0), (2, 3), (1, 2)]) 2
                  part293
                  part294
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 0), (0, 0), (2, 3), (1, 2), (2, 2)]) 3
                    part295
                    part296
                    part297
                    part298)
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 0), (0, 0), (2, 3), (1, 2), (2, 3)]) 3
                    part299
                    part300
                    part301
                    part302))
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 0), (0, 0), (2, 3), (1, 3)]) 2
                  part303
                  part304
                  part305
                  part306)))
            part307)
          part308
          part309
          (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 3)])
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 3), (0, 0)]) 2
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 3), (0, 0), (2, 0)]) 1
                part310
                part311
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 3), (0, 0), (2, 0), (1, 2)]) 2
                  part312
                  part313
                  part314
                  part315)
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 3), (0, 0), (2, 0), (1, 3)]) 2
                  part316
                  part317
                  part318
                  part319))
              part320
              part321
              part322)
            part323))))
    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3)]) 1
      part324
      part325
      (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 3), (1, 2)])
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 2), (0, 0)]) 2
          (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 2), (0, 0), (2, 0)]) 2
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 2), (0, 0), (2, 0), (2, 0)]) 3
              part326
              part327
              part328
              part329)
            part330
            part331
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 2), (0, 0), (2, 0), (2, 3)]) 1
              part332
              part333
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 2), (0, 0), (2, 0), (2, 3), (1, 2)]) 2
                part334
                part335
                part336
                part337)
              part338))
          part339
          part340
          part341)
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 2), (0, 1)]) 2
          (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 3), (1, 2), (0, 1), (2, 0)])
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 2), (0, 1), (2, 0), (0, 0)]) 1
              part342
              part343
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 2), (0, 1), (2, 0), (0, 0), (1, 2)]) 2
                part344
                part345
                part346
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 3), (1, 2), (0, 1), (2, 0), (0, 0), (1, 2), (2, 3)]) 2
                  part347
                  part348
                  part349
                  part350))
              part351)
            part352)
          part353
          part354
          part355))
      part356))

theorem rootComparison : StrictOnBlock .g6 shardRoot :=
  SecondMomentReplay.full_root_sound (cutoff := 43 / 32)
    (fun q h => SecondMomentTail.energy_g6_gt_of_x q (by simpa only [Rat.cast_div, Rat.cast_ofNat] using h))
    lower

end FivePointEnergy.Tasks.G6.Batches.g6_root0_1012031.Root1012031
