module

public import FivePointEnergy.Tasks.G6.ReducedCoverage
public import FivePointEnergy.Tasks.G6.PairTangent
import Mathlib.Tactic.NormNum

/-! Cubic comparison on the closed extended G6-N root. The linear-energy identity
controls the sum of the ten pair variables; a tangent to the cubic bounds the nine
other pairs while the north-pole pair supplies the strict margin. -/

public section

namespace FivePointEnergy.Tasks.G6.CubicTail

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

/-- A single close pair, together with the linear energy bound, closes the cubic tail. -/
theorem energy_G3_gt_tbp_of_x (p : Parameters) (hx : 19 / 10 ≤ p 0 0) :
    energy (G 3) tbp < energy (G 3) (avatar p) :=
  PairTangent.energy_g3_gt_of_x p hx

/-- The analytic comparison closes every cubic box above the proved cutoff. -/
theorem strictOnBlock_g3_of_x {b : Block} (hx : (19 / 10 : ℝ) ≤ ((b 0).xlo : ℝ)) :
    StrictOnBlock .g3 b :=
  PairTangent.strictOnBlock_g3_of_x hx

/-- The extended mother root, including the shared face at x = 2. -/
theorem strictOnBlock_g3_extendedInitial : StrictOnBlock .g3 extendedInitial :=
  strictOnBlock_g3_of_x (by norm_num [extendedInitial, replace, rect])

open FivePointEnergy.Tasks.G6.ReducedCoverage

/-- The unextended retained boxes suffice for the cubic proof. -/
theorem fullDomain_g3_of_ordinary_retained
    (h : ∀ r : Region, r.extended = false → RetainedComparisons .g3 r) :
    FullDomainComparison .g3 := by
  apply fullDomain_of_blocks .g3
  intro r _
  cases r with
  | near => exact strictOnBlock_of_retained (h .near rfl)
  | ordinaryLower => exact strictOnBlock_of_retained (h .ordinaryLower rfl)
  | ordinaryUpper => exact strictOnBlock_of_retained (h .ordinaryUpper rfl)
  | extendedLower =>
    exact strictOnBlock_g3_of_x (by norm_num [Region.box, extendedInitial, replace, rect])
  | extendedUpper =>
    exact strictOnBlock_g3_of_x (by norm_num [Region.box, extendedInitial, replace, rect])

end FivePointEnergy.Tasks.G6.CubicTail
