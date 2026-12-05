module

public import FivePointEnergy.TaskStatements.Numerics.G2
public import FivePointEnergy.Tasks.G2.Task_G2_6.SlackWeights
import Mathlib.Tactic.NormNum

/-! # G2-6, base power 10 (Schwartz v4, §5.5, Lemma 5.6)

The scope `G2-6 · k=10`. `SlackWeights.powerBound_of_slack` bounds every seventh mixed partial
of `pairPower 10` and of `northPower 10` by `W · ∏_{j<7} 3(10 + j)`, where `W` bounds the
slack-weighted sizes of the merged term lists of `pairBase^10` (1561 monomials, exact size
`171751322993/16`) and of `northBase^10` (exact size `19148800`). The kernel evaluates both.

With `W = 10734457688` the bound is about `1.4·10^21`, and the scaled inequality
`taylorScale^4 · 4M / 24 / 32 ≤ 37643` holds with the budget `M ≤ 37643·192·2^68/2401 ≈ 8.9·10^23`.
-/

namespace FivePointEnergy.Tasks.G2.Task_G2_6.Power10

public abbrev Statement : Prop :=
  FivePointEnergy.TaskStatements.Numerics.G2.Power10

open FivePointEnergy.TaskStatements.G2 FivePointEnergy.TaskStatements.Numerics.G2
open FivePointEnergy.Tasks.G2.Task_G2_6.SlackWeights

set_option maxRecDepth 100000 in
theorem pair10 : slackWeightQ (polyPow pairTerms 10) ≤ 10734457688 := by decide +kernel

set_option maxRecDepth 100000 in
theorem north10 : slackWeightQ (polyPow northTerms 10) ≤ 10734457688 := by decide +kernel

theorem scale10 :
    taylorScale ^ 4 * (4 * (((10734457688 : ℚ) : ℝ) * (growth 10 : ℝ))) / 24 / 32 ≤ 37643 := by
  norm_num [taylorScale, growth, Finset.prod_range_succ]

/-- G2-6, base power 10, including the factor `1/32` of the scaled potential. -/
public theorem proof : Statement :=
  powerBound_of_slack 10 (by norm_num) pair10 north10 (by rw [ite_eq_left rfl]; exact scale10)

end FivePointEnergy.Tasks.G2.Task_G2_6.Power10
