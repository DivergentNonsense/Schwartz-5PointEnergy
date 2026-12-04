module

public import FivePointEnergy.TaskStatements.G1

/-! Numerical statements for the negative-exponent interpolation in G1-N. -/

@[expose] public section

noncomputable section

namespace FivePointEnergy.TaskStatements.Numerics.G1

open FivePointEnergy.TaskStatements.G1 (negativeCoeff negativeInterpolant psi)

/-- The endpoint derivative expression δ(s) = ψₛ(0) is positive for -2 < s < 0. -/
def DeltaPositive : Prop :=
  ∀ s ∈ Set.Ioo (-2 : ℝ) 0, 0 < (psi s (negativeInterpolant s)).eval 0

/-- The four nonconstant coefficients are positive, and Γₛ(0) = Pₛ(4) is negative. -/
def CoefficientsAndOrigin : Prop :=
  ∀ s ∈ Set.Ioo (-2 : ℝ) 0,
    (∀ i : Fin 4, 0 < negativeCoeff s i.succ) ∧ (negativeInterpolant s).eval 4 < 0

end FivePointEnergy.TaskStatements.Numerics.G1
