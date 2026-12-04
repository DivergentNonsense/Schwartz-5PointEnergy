module

public import FivePointEnergy.TaskStatements.Numerics.G1
public import FivePointEnergy.Tasks.G1.Task_G1_N.Identities
public import FivePointEnergy.Tasks.G1.Task_G1_N.TaylorCert
public import FivePointEnergy.Tasks.G1.Task_G1_N.CertificateData

/-! Positivity of the four nonconstant coefficients and negativity at the origin. -/

namespace FivePointEnergy.Tasks.G1.Task_G1_N.CoefficientsAndOrigin

public abbrev Statement : Prop :=
  FivePointEnergy.TaskStatements.Numerics.G1.CoefficientsAndOrigin

/-
The four coefficients and the value at 4 are rational combinations of
2 ^ u, 3 ^ u, 4 ^ u, u * 2 ^ u and u * 3 ^ u with u = -s / 2.  `Identities`
rewrites them as `claim` values and `TaylorCert` certifies positivity on (0, 1).
-/

public theorem proof : Statement := by
  intro s hs
  have hu : -s / 2 ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor <;> linarith [hs.1, hs.2]
  refine ⟨fun i => ?_, ?_⟩
  · rw [coeff_identity s i]
    exact coeff_positive i (-s / 2) hu
  · rw [origin_identity s]
    exact neg_lt_zero.mpr (origin_positive (-s / 2) hu)

end FivePointEnergy.Tasks.G1.Task_G1_N.CoefficientsAndOrigin
