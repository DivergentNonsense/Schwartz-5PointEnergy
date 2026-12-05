module

public import FivePointEnergy.TaskStatements.Numerics.G2
public import FivePointEnergy.Tasks.G2.Task_G2_6.SlackWeights
import Mathlib.Tactic.NormNum

/-! # G2-6, base powers 4, 5 and 6 (Schwartz v4, §5.5, Lemma 5.6)

The scope `G2-6 · k=4,5,6`. `SlackWeights.powerBound_of_slack` bounds every seventh mixed
partial of `pairPower k` and of `northPower k` by `W_k · ∏_{j<7} 3(k + j)`, where `W_k` bounds
the slack-weighted size of the merged term lists of `pairBase^k` (129, 231 and 377 monomials)
and of `northBase^k`. The kernel evaluates both sizes exactly.

| `k` | exact pair size | `W_k` | `W_k · ∏_{j<7} 3(k + j)` |
| --- | --- | --- | --- |
| 4 | 43243/2 | 21622 | about `2.9·10^13` |
| 5 | 196149 | 196149 | about `7.1·10^14` |
| 6 | 6982303/4 | 1745576 | about `1.5·10^16` |

All three are below the budget `3·2^68/2401 ≈ 3.7·10^17` of `taylorScale^4 · 4M / 24 ≤ 1/2`.
-/

namespace FivePointEnergy.Tasks.G2.Task_G2_6.Powers456

public abbrev Statement : Prop :=
  FivePointEnergy.TaskStatements.Numerics.G2.Powers456

open FivePointEnergy.TaskStatements.G2 FivePointEnergy.TaskStatements.Numerics.G2
open FivePointEnergy.Tasks.G2.Task_G2_6.SlackWeights

set_option maxRecDepth 100000 in
theorem pair4 : slackWeightQ (polyPow pairTerms 4) ≤ 21622 := by decide +kernel

set_option maxRecDepth 100000 in
theorem north4 : slackWeightQ (polyPow northTerms 4) ≤ 21622 := by decide +kernel

set_option maxRecDepth 100000 in
theorem pair5 : slackWeightQ (polyPow pairTerms 5) ≤ 196149 := by decide +kernel

set_option maxRecDepth 100000 in
theorem north5 : slackWeightQ (polyPow northTerms 5) ≤ 196149 := by decide +kernel

set_option maxRecDepth 100000 in
theorem pair6 : slackWeightQ (polyPow pairTerms 6) ≤ 1745576 := by decide +kernel

set_option maxRecDepth 100000 in
theorem north6 : slackWeightQ (polyPow northTerms 6) ≤ 1745576 := by decide +kernel

theorem scale4 : taylorScale ^ 4 * (4 * (((21622 : ℚ) : ℝ) * (growth 4 : ℝ))) / 24 ≤ 1 / 2 := by
  norm_num [taylorScale, growth, Finset.prod_range_succ]

theorem scale5 : taylorScale ^ 4 * (4 * (((196149 : ℚ) : ℝ) * (growth 5 : ℝ))) / 24 ≤ 1 / 2 := by
  norm_num [taylorScale, growth, Finset.prod_range_succ]

theorem scale6 : taylorScale ^ 4 * (4 * (((1745576 : ℚ) : ℝ) * (growth 6 : ℝ))) / 24 ≤ 1 / 2 := by
  norm_num [taylorScale, growth, Finset.prod_range_succ]

/-- G2-6, base powers 4, 5 and 6. -/
public theorem proof : Statement :=
  ⟨powerBound_of_slack 4 (by norm_num) pair4 north4 (by rw [ite_eq_right (by norm_num)]; exact scale4),
    powerBound_of_slack 5 (by norm_num) pair5 north5 (by rw [ite_eq_right (by norm_num)]; exact scale5),
    powerBound_of_slack 6 (by norm_num) pair6 north6 (by rw [ite_eq_right (by norm_num)]; exact scale6)⟩

end FivePointEnergy.Tasks.G2.Task_G2_6.Powers456
