module

public import FivePointEnergy.Tasks.G2.Task_G2_3.PowerChecks.North0

/-! Exact replays of truncated products for the north location 1. -/

public section

set_option Elab.async false

namespace FivePointEnergy.Tasks.G2.Task_G2_3.PowerChecks.North1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem check2 : checkJet 6 (readJet northPower1_2)
    (mulJet (readJet northPower1_1) (readJet northPower1_1)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem check4 : checkJet 6 (readJet northPower1_4)
    (mulJet (readJet northPower1_2) (readJet northPower1_2)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem check5 : checkJet 6 (readJet northPower1_5)
    (mulJet (readJet northPower1_4) (readJet northPower1_1)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem check6 : checkJet 6 (readJet northPower1_6)
    (mulJet (readJet northPower1_4) (readJet northPower1_2)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem check10 : checkJet 6 (readJet northPower1_10)
    (mulJet (readJet northPower1_5) (readJet northPower1_5)) = true := by decide +kernel

end FivePointEnergy.Tasks.G2.Task_G2_3.PowerChecks.North1
