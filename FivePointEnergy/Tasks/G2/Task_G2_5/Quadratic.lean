module

public import FivePointEnergy.TaskStatements.G2
import FivePointEnergy.Tasks.G2.Task_G2_5.Conditional
import FivePointEnergy.Tasks.G2.Task_G2_5.Quadratic.Hessian
import FivePointEnergy.Tasks.G2.Task_G2_N.Taylor
import Mathlib.Tactic.NormNum

/-! The quadratic-energy comparison on `Ω₀`, for the local comparison of the double-sharp
potential. The proof uses local Taylor estimates and the exact centre Hessian. -/

public section

open FivePointEnergy.Contracts FivePointEnergy.TaskStatements.G2

namespace FivePointEnergy.Tasks.G2.Task_G2_5.Quadratic

private theorem chart_lt {q : Coordinates} (hq : q ∈ localCube) (hne : q ≠ tbpCenter) :
    chartEnergy tbpCenter < chartEnergy q := by
  refine Task_G2_N.center_lt_five contDiff_chartEnergy
    (lam := 1) (M3 := 100) (M4 := 20 * summandBound 4) (M5 := 20 * summandBound 5)
    stationary (fun v => by simpa only [one_mul] using hessian_margin v)
    third_bound (fun I => global_bound I tbpCenter) (fun I y _ => global_bound I y) ?_ hq hne
  norm_num [Conditional.taylorScale_eq, summandBound, Finset.prod_range_succ]

/-- Away from the centre, the quadratic energy on the closed cube is strictly larger. -/
theorem local_lt : ∀ p ∈ omega0, p ≠ fromCoordinates tbpCenter →
    energy (G 2) tbp < avatarEnergy (G 2) p := by
  refine Conditional.localStrict_of_cube fun q hq hne => ?_
  simpa only [avatarEnergy_eq_chartEnergy] using chart_lt hq hne

/-- The local weak comparison of the quadratic auxiliary potential. -/
theorem local_le : ∀ p ∈ omega0, energy (G 2) tbp ≤ avatarEnergy (G 2) p := by
  intro p hp
  by_cases h : p = fromCoordinates tbpCenter
  · simp [h, avatarEnergy, avatar_tbpCenter]
  · exact (local_lt p hp h).le

end FivePointEnergy.Tasks.G2.Task_G2_5.Quadratic
