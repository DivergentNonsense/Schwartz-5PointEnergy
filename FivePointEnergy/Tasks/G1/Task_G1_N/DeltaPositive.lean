module

public import FivePointEnergy.TaskStatements.Numerics.G1
public import FivePointEnergy.Tasks.G1.Task_G1_N.Identities
public import FivePointEnergy.Tasks.G1.Task_G1_N.TaylorCert
public import FivePointEnergy.Tasks.G1.Task_G1_N.CertificateData

/-! Negative-exponent interpolation endpoint derivative. -/

namespace FivePointEnergy.Tasks.G1.Task_G1_N.DeltaPositive

public abbrev Statement : Prop :=
  FivePointEnergy.TaskStatements.Numerics.G1.DeltaPositive

/-
Expand ψₛ(0) using the existing Case 4 polynomial. Prove positivity near both
endpoints and cover the middle interval with exact rational Taylor certificates.
-/

public theorem proof : Statement := by
  intro s hs
  have hu : -s / 2 ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor <;> linarith [hs.1, hs.2]
  rw [delta_identity s]
  exact delta_positive (-s / 2) hu

end FivePointEnergy.Tasks.G1.Task_G1_N.DeltaPositive
