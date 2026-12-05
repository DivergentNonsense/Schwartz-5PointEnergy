module

public import FivePointEnergy.Tasks.G2.Task_G2_3.JetData

/-! Exact replays of truncated products for the pair location 0, 1. -/

public section

namespace FivePointEnergy.Tasks.G2.Task_G2_3.PowerChecks.Pair01

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem check2 : checkJet 6 (readJet pairPower0_1_2)
    (mulJet (readJet pairPower0_1_1) (readJet pairPower0_1_1)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem check4 : checkJet 6 (readJet pairPower0_1_4)
    (mulJet (readJet pairPower0_1_2) (readJet pairPower0_1_2)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem check5 : checkJet 6 (readJet pairPower0_1_5)
    (mulJet (readJet pairPower0_1_4) (readJet pairPower0_1_1)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem check6 : checkJet 6 (readJet pairPower0_1_6)
    (mulJet (readJet pairPower0_1_4) (readJet pairPower0_1_2)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem check10 : checkJet 6 (readJet pairPower0_1_10)
    (mulJet (readJet pairPower0_1_5) (readJet pairPower0_1_5)) = true := by decide +kernel

end FivePointEnergy.Tasks.G2.Task_G2_3.PowerChecks.Pair01
