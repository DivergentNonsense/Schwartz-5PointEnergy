module

public import FivePointEnergy.Tasks.G6.Batches.g10Sharp_root0_1012031.Root1012031.Base
import FivePointEnergy.Tasks.G6.Batches.g10Sharp_root0_1012031.Root1012031.Part00
import FivePointEnergy.Tasks.G6.Batches.g10Sharp_root0_1012031.Root1012031.Part01
import FivePointEnergy.Tasks.G6.Batches.g10Sharp_root0_1012031.Root1012031.Part02
import FivePointEnergy.Tasks.G6.Batches.g10Sharp_root0_1012031.Root1012031.Part03
import FivePointEnergy.Tasks.G6.Batches.g10Sharp_root0_1012031.Root1012031.Part04
import FivePointEnergy.Tasks.G6.Batches.g10Sharp_root0_1012031.Root1012031.Part05

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Batches.g10Sharp_root0_1012031.Root1012031

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open FivePointEnergy.Tasks.G6.PairBatches

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

private theorem lower : StrictOnBlock .g10Sharp (SecondMomentReplay.checkedRoot shardRoot (39 / 32)) :=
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
                part18
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 0), (2, 3)]) 1
                  part19
                  part20
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 0), (2, 3), (1, 2)]) 3
                    part21
                    part22
                    part23
                    part24)
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 0), (2, 3), (1, 3)]) 3
                    part25
                    part26
                    part27
                    part28)))
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 1)]) 1
                part29
                part30
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 1), (1, 2)]) 2
                  part31
                  part32
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 1), (1, 2), (2, 2)]) 3
                    part33
                    part34
                    part35
                    part36)
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 1), (1, 2), (2, 3)]) 3
                    part37
                    part38
                    part39
                    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 1), (1, 2), (2, 3), (3, 3)]) 2
                      part40
                      part41
                      part42
                      part43)))
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 1), (1, 3)]) 2
                  part44
                  part45
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 1), (1, 3), (2, 2)]) 3
                    part46
                    part47
                    part48
                    part49)
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 1), (1, 3), (2, 3)]) 3
                    part50
                    part51
                    part52
                    (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 2), (2, 3), (0, 1), (1, 3), (2, 3), (3, 3)]) 2
                      part53
                      part54
                      part55
                      part56))))))
          (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3)]) 2
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 0)]) 3
              part57
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 0), (3, 1)]) 3
                part58
                part59
                part60
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 0), (3, 1), (3, 3)]) 3
                  part61
                  part62
                  part63
                  part64))
              part65
              part66)
            part67
            part68
            (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3)])
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 0)]) 1
                part69
                part70
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 0), (1, 2)]) 2
                  part71
                  part72
                  part73
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 0), (1, 2), (2, 3)]) 3
                    part74
                    part75
                    part76
                    part77))
                part78)
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 1)]) 2
                part79
                part80
                part81
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 1), (2, 3)]) 1
                  part82
                  part83
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 1), (2, 3), (1, 2)]) 3
                    part84
                    part85
                    part86
                    part87)
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 0), (1, 3), (2, 3), (0, 1), (2, 3), (1, 3)]) 3
                    part88
                    part89
                    part90
                    part91))))))
        part92
        part93
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3)]) 1
          part94
          part95
          (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2)]) 2
            (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0)])
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 0)]) 1
                part96
                part97
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 0), (1, 2)]) 2
                  part98
                  part99
                  part100
                  part101)
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 0), (1, 3)]) 2
                  part102
                  part103
                  part104
                  part105))
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 1)]) 1
                part106
                part107
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 1), (1, 2)]) 2
                  part108
                  part109
                  part110
                  part111)
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 2), (2, 0), (0, 1), (1, 3)]) 2
                  part112
                  part113
                  part114
                  part115)))
            part116
            part117
            part118)
          (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 3)]) 2
            (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 3), (2, 0)])
              part119
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 3), (2, 0), (0, 1)]) 1
                part120
                part121
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 0), (2, 3), (1, 3), (2, 0), (0, 1), (1, 2)]) 2
                  part122
                  part123
                  part124
                  part125)
                part126))
            part127
            part128
            part129)))
      (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1)]) 1
        part130
        part131
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2)]) 2
          (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0)])
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 0)]) 2
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 0), (2, 0)]) 3
                part132
                part133
                part134
                part135)
              part136
              part137
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 0), (2, 3)]) 1
                part138
                part139
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 0), (2, 3), (1, 2)]) 2
                  part140
                  part141
                  part142
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 0), (2, 3), (1, 2), (2, 3)]) 3
                    part143
                    part144
                    part145
                    part146))
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 0), (2, 3), (1, 3)]) 2
                  part147
                  part148
                  part149
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 0), (2, 3), (1, 3), (2, 3)]) 3
                    part150
                    part151
                    part152
                    part153))))
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 1)]) 1
              part154
              part155
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 1), (1, 2)]) 2
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 1), (1, 2), (2, 0)]) 2
                  part156
                  part157
                  part158
                  part159)
                part160
                part161
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 1), (1, 2), (2, 3)]) 2
                  part162
                  part163
                  part164
                  part165))
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 1), (1, 3)]) 2
                part166
                part167
                part168
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 0), (0, 1), (1, 3), (2, 3)]) 2
                  part169
                  part170
                  part171
                  part172))))
          part173
          part174
          (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 3)])
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 3), (0, 0)]) 2
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 3), (0, 0), (2, 0)]) 1
                part175
                part176
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 3), (0, 0), (2, 0), (1, 2)]) 2
                  part177
                  part178
                  part179
                  part180)
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 3), (0, 0), (2, 0), (1, 3)]) 2
                  part181
                  part182
                  part183
                  part184))
              part185
              part186
              part187)
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 3), (0, 1)]) 2
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 2), (2, 3), (0, 1), (2, 0)]) 1
                part188
                part189
                part190
                part191)
              part192
              part193
              part194)))
        (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3)]) 2
          (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 0)])
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 0), (0, 0)]) 2
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 0), (0, 0), (2, 0)]) 3
                part195
                part196
                part197
                part198)
              part199
              part200
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 0), (0, 0), (2, 3)]) 1
                part201
                part202
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 0), (0, 0), (2, 3), (1, 2)]) 2
                  part203
                  part204
                  part205
                  (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 0), (0, 0), (2, 3), (1, 2), (2, 3)]) 3
                    part206
                    part207
                    part208
                    part209))
                (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 0), (0, 0), (2, 3), (1, 3)]) 2
                  part210
                  part211
                  part212
                  part213)))
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 0), (0, 1)]) 1
              part214
              part215
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 0), (0, 1), (1, 2)]) 2
                part216
                part217
                part218
                part219)
              part220))
          part221
          part222
          (Task_G6_4.strictOnBlock_of_bisect (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 3)])
            (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 3), (0, 0)]) 2
              (Task_G6_4.strictOnBlock_of_quarter (b := boxAt [(1, 2), (0, 1), (1, 3), (2, 3), (0, 0), (2, 0)]) 1
                part223
                part224
                part225
                part226)
              part227
              part228
              part229)
            part230))))
    part231)

theorem rootComparison : StrictOnBlock .g10Sharp shardRoot :=
  SecondMomentReplay.full_root_sound (cutoff := 39 / 32)
    (fun q h => SecondMomentTail.energy_g10Sharp_gt_of_x q (by simpa only [Rat.cast_div, Rat.cast_ofNat] using h))
    lower

end FivePointEnergy.Tasks.G6.Batches.g10Sharp_root0_1012031.Root1012031
