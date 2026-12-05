module

public import FivePointEnergy.Tasks.G2.Task_G2_3.PowerChecks.Pair02

/-! Exact replays of truncated products for the pair location 1, 3. -/

public section

set_option Elab.async false

namespace FivePointEnergy.Tasks.G2.Task_G2_3.PowerChecks.Pair13

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem check2 : checkJet 6 (readJet pairPower1_3_2)
    (mulJet (readJet pairPower1_3_1) (readJet pairPower1_3_1)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem check4 : checkJet 6 (readJet pairPower1_3_4)
    (mulJet (readJet pairPower1_3_2) (readJet pairPower1_3_2)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem check5 : checkJet 6 (readJet pairPower1_3_5)
    (mulJet (readJet pairPower1_3_4) (readJet pairPower1_3_1)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem check6 : checkJet 6 (readJet pairPower1_3_6)
    (mulJet (readJet pairPower1_3_4) (readJet pairPower1_3_2)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem check10 : checkJet 6 (readJet pairPower1_3_10)
    (mulJet (readJet pairPower1_3_5) (readJet pairPower1_3_5)) = true := by decide +kernel

end FivePointEnergy.Tasks.G2.Task_G2_3.PowerChecks.Pair13
