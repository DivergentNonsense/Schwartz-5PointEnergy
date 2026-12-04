module

public import FivePointEnergy.G6.LeafSound

public section

namespace FivePointEnergy.G6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g4_checked : check .g4 root4 tree4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g10sharp_checked : check .g10sharp root10 tree10 = true := by decide +kernel

theorem g4_closed_sample
    (energySound : ∀ b, leafCheck .g4 b = true → EnergyConclusion .g4 b) :
    EnergyConclusion .g4 root4 :=
  covers_of_check .g4 energySound root4 tree4 g4_checked

theorem g10sharp_closed_sample
    (energySound : ∀ b, leafCheck .g10sharp b = true → EnergyConclusion .g10sharp b) :
    EnergyConclusion .g10sharp root10 :=
  covers_of_check .g10sharp energySound root10 tree10 g10sharp_checked

theorem g4_of_energy_estimates
    (estimates : EnergyLeafEstimates .g4 root4 tree4) : EnergyConclusion .g4 root4 :=
  covers_of_estimates .g4 root4 tree4 g4_checked estimates

theorem g10sharp_of_energy_estimates
    (estimates : EnergyLeafEstimates .g10sharp root10 tree10) : EnergyConclusion .g10sharp root10 :=
  covers_of_estimates .g10sharp root10 tree10 g10sharp_checked estimates


end FivePointEnergy.G6


