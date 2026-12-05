module

public import FivePointEnergy.Tasks.G2.Task_G2_3.PowerChecks.Pair23

/-! Exact replays of truncated products for the north location 2. -/

public section

set_option Elab.async false

namespace FivePointEnergy.Tasks.G2.Task_G2_3.PowerChecks.North2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem check2 : checkJet 6 (readJet northPower2_2)
    (mulJet (readJet northPower2_1) (readJet northPower2_1)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem check4 : checkJet 6 (readJet northPower2_4)
    (mulJet (readJet northPower2_2) (readJet northPower2_2)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem check5 : checkJet 6 (readJet northPower2_5)
    (mulJet (readJet northPower2_4) (readJet northPower2_1)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem check6 : checkJet 6 (readJet northPower2_6)
    (mulJet (readJet northPower2_4) (readJet northPower2_2)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem check10 : checkJet 6 (readJet northPower2_10)
    (mulJet (readJet northPower2_5) (readJet northPower2_5)) = true := by decide +kernel

end FivePointEnergy.Tasks.G2.Task_G2_3.PowerChecks.North2
