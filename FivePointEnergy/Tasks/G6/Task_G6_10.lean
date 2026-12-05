module

public import FivePointEnergy.Tasks.G6.Batches.g10SharpSharp_root0_0023131

namespace FivePointEnergy.Tasks.G6.Task_G6_10

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

/-- Strict comparison throughout the competition region, including its boundary. -/
public theorem proof : FullDomainComparison .g10SharpSharp :=
  Batches.g10SharpSharp_root0_0023131.fullDomain

/-- The double-sharp energy exceeds its TBP value by more than two throughout Υ. -/
public theorem energy_gt_14363 {q : Parameters} (hq : q ∈ upsilon) :
    (14363 : ℝ) < Contracts.avatarEnergy PotentialId.g10SharpSharp.potential q :=
  Batches.g10SharpSharp_root0_0023131.energy_gt_14363 hq

end FivePointEnergy.Tasks.G6.Task_G6_10
