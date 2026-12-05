module

public import FivePointEnergy.Tasks.G2.Task_G2_3.Aggregate
public import FivePointEnergy.Tasks.G2.Task_G2_3.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The derivatives of the quadratic potential on the seven-coordinate chart. -/

@[expose] public section

open scoped BigOperators

namespace FivePointEnergy.Tasks.G2.Task_G2_5.Quadratic

open FivePointEnergy.Contracts FivePointEnergy.TaskStatements.G2
open FivePointEnergy.Tasks.G2.Task_G2_3
open FivePointEnergy.Tasks.G2.Task_G2_6.Energy FivePointEnergy.Tasks.G2.Task_G2_6.SlackWeights

/-- The chart expression for the local quadratic energy. -/
noncomputable def chartEnergy : Coordinates → ℝ := termSum 2

theorem avatarEnergy_eq_chartEnergy (q : Coordinates) :
    avatarEnergy (G 2) (fromCoordinates q) = chartEnergy q := by
  rw [avatarEnergy, Task_G2_1.energy_avatar]
  simp only [chartEnergy, termSum, northPower_sel, pairPower_sel, G, sub_sub_cancel]

theorem contDiff_chartEnergy : ContDiff ℝ ⊤ chartEnergy := contDiff_termSum 2

private theorem mixedPartial_sum {ι : Type*} {m : ℕ} (s : Finset ι)
    {f : ι → Coordinates → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ ⊤ (f i)) (I : Fin m → Fin 7)
    (q : Coordinates) :
    mixedPartial I (fun x => ∑ i ∈ s, f i x) q = ∑ i ∈ s, mixedPartial I (f i) q := by
  unfold mixedPartial
  rw [iteratedFDeriv_fun_sum_apply fun i hi => (hf i hi).contDiffAt.of_le le_top]
  simp

private theorem mixedPartial_add {m : ℕ} {f g : Coordinates → ℝ}
    (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) (I : Fin m → Fin 7) (q : Coordinates) :
    mixedPartial I (fun x => f x + g x) q = mixedPartial I f q + mixedPartial I g q := by
  unfold mixedPartial
  rw [show (fun x => f x + g x) = f + g from rfl,
    iteratedFDeriv_add_apply (hf.contDiffAt.of_le le_top) (hg.contDiffAt.of_le le_top)]
  rfl

private theorem mixedPartial_chartEnergy {m : ℕ} (I : Fin m → Fin 7) (q : Coordinates) :
    mixedPartial I chartEnergy q =
      (∑ i : Fin 4, match projectWord (northSel i) I with
        | none => 0
        | some J => mixedPartial J (northPower 2) (selMap (northSel i) q)) +
      ∑ i : Fin 4, ∑ j : Fin 4, if i < j then
        (match projectWord (pairSel i j) I with
        | none => 0
        | some J => mixedPartial J (pairPower 2) (selMap (pairSel i j) q)) else 0 := by
  unfold chartEnergy termSum
  rw [mixedPartial_add (ContDiff.sum fun i _ => contDiff_north_term 2 i)
    (ContDiff.sum fun i _ => ContDiff.sum fun j _ => contDiff_pair_term 2 i j),
    mixedPartial_sum _ (fun i _ => contDiff_north_term 2 i),
    mixedPartial_sum _ (fun i _ => ContDiff.sum fun j _ => contDiff_pair_term 2 i j)]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    cases h : projectWord (northSel i) I <;>
      simpa only [h] using mixedPartial_comp_selMap (contDiff_northPower 2) (northSel_inj i) I q
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [mixedPartial_sum _ (fun j _ => contDiff_pair_term 2 i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i < j
    · simp only [h, ite_true]
      cases hJ : projectWord (pairSel i j) I <;>
        simpa only [hJ] using mixedPartial_comp_selMap (contDiff_pairPower 2) (pairSel_inj i j h) I q
    · simp [h, mixedPartial]

/-- At the centre, all mixed partials are evaluated exactly in `ℚ(√3)`. -/
def centerQ {m : ℕ} (I : Fin m → Fin 7) : Quad :=
  (∑ i : Fin 4, northContributionQ 2 i I) + ∑ i : Fin 4, ∑ j : Fin 4, pairContributionQ 2 i j I

theorem centerQ_sound {m : ℕ} (I : Fin m → Fin 7) :
    realValue (centerQ I) = mixedPartial I chartEnergy tbpCenter := by
  simp only [centerQ, map_add, map_sum, mixedPartial_chartEnergy]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    cases h : projectWord (northSel i) I <;> simp [northContributionQ, h, real_centerNorthQ]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i < j
    · cases hJ : projectWord (pairSel i j) I <;>
        simp [pairContributionQ, h, hJ, real_centerPairQ]
    · simp [pairContributionQ, h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem stationary_check (i : Fin 7) : centerQ (fun _ : Fin 1 => i) = 0 := by
  fin_cases i <;> decide +kernel

theorem stationary (i : Fin 7) : mixedPartial (fun _ : Fin 1 => i) chartEnergy tbpCenter = 0 := by
  rw [← centerQ_sound, stationary_check, map_zero]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem third_check :
    ((wordsGE 7 3 0).all fun I => decide (absoluteBound (centerQ I) ≤ 100)) = true := by
  decide +kernel

theorem third_bound (I : Fin 3 → Fin 7) : |mixedPartial I chartEnergy tbpCenter| ≤ 100 := by
  obtain ⟨J, hJ, heq⟩ := mixedPartial_sorted contDiff_chartEnergy I tbpCenter
  rw [heq, ← centerQ_sound]
  have hmem : J ∈ wordsGE 7 3 0 := mem_wordsGE hJ fun _ => Nat.zero_le _
  have h : absoluteBound (centerQ J) ≤ 100 :=
    of_decide_eq_true (List.all_eq_true.mp third_check J hmem)
  exact (abs_realValue_le _).trans (by exact_mod_cast h)

private theorem pair_weight : slackWeightQ (polyPow pairTerms 2) ≤ 240 := by decide +kernel

private theorem north_weight : slackWeightQ (polyPow northTerms 2) ≤ 240 := by decide +kernel

/-- One summand's bound at order `m` follows by reusing the slack-weighted recurrence. -/
noncomputable def summandBound (m : ℕ) : ℝ :=
  240 * ∏ t ∈ Finset.range m, (3 * ((2 : ℕ) + t) : ℝ)

private theorem abs_mixedPartial_pair_le {m : ℕ} (J : Fin m → Fin 4) (y : Coord 4) :
    |mixedPartial J (pairPower 2) y| ≤ summandBound m := by
  have hfun : pairPower 2 = evalTerms (polyPow pairTerms 2) := by
    funext q
    rw [evalTerms_polyPow, evalTerms_pairTerms]
    rfl
  rw [hfun, summandBound]
  refine (abs_mixedPartial_le_slack (good_polyPow good_pairTerms 2) J y).trans ?_
  gcongr
  rw [← slackWeightQ_cast]
  exact_mod_cast pair_weight

private theorem abs_mixedPartial_north_le {m : ℕ} (J : Fin m → Fin 2) (y : Coord 2) :
    |mixedPartial J (northPower 2) y| ≤ summandBound m := by
  have hfun : northPower 2 = evalTerms (polyPow northTerms 2) ∘ embed := by
    funext q
    simp only [Function.comp_apply, evalTerms_polyPow, evalTerms_northTerms_embed, northPower]
  have heq : mixedPartial J (northPower 2) y =
      mixedPartial (fun t => Fin.castLE (by decide) (J t))
        (evalTerms (polyPow northTerms 2)) (embed y) := by
    unfold mixedPartial
    rw [hfun, ContinuousLinearMap.iteratedFDeriv_comp_right embed
      (Task_G2_4.contDiff_evalTerms _) y le_top]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, embed_coordDirection]
  rw [heq, summandBound]
  refine (abs_mixedPartial_le_slack (good_polyPow good_northTerms 2) _ (embed y)).trans ?_
  gcongr
  rw [← slackWeightQ_cast]
  exact_mod_cast north_weight

/-- A global bound on orders four and five is enough for the small chart cube. -/
theorem global_bound {m : ℕ} (I : Fin m → Fin 7) (q : Coordinates) :
    |mixedPartial I chartEnergy q| ≤ 20 * summandBound m := by
  let n (i : Fin 4) : ℝ := match projectWord (northSel i) I with
    | none => 0
    | some J => mixedPartial J (northPower 2) (selMap (northSel i) q)
  let f (i j : Fin 4) : ℝ := if i < j then
    (match projectWord (pairSel i j) I with
     | none => 0
     | some J => mixedPartial J (pairPower 2) (selMap (pairSel i j) q)) else 0
  have hM : 0 ≤ summandBound m := by
    unfold summandBound
    positivity
  have hn (i : Fin 4) : |n i| ≤ summandBound m := by
    unfold n
    cases projectWord (northSel i) I with
    | none => simpa using hM
    | some J => exact abs_mixedPartial_north_le J _
  have hf (i j : Fin 4) : |f i j| ≤ summandBound m := by
    unfold f
    by_cases h : i < j
    · simp only [h, ite_true]
      cases projectWord (pairSel i j) I with
      | none => simpa using hM
      | some J => exact abs_mixedPartial_pair_le J _
    · simpa [h] using hM
  rw [mixedPartial_chartEnergy]
  change |(∑ i, n i) + ∑ i, ∑ j, f i j| ≤ _
  calc
    _ ≤ (∑ i, |n i|) + ∑ i, ∑ j, |f i j| :=
      (abs_add_le _ _).trans <| add_le_add (Finset.abs_sum_le_sum_abs _ _) <|
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ (∑ _ : Fin 4, summandBound m) +
          ∑ _ : Fin 4, ∑ _ : Fin 4, summandBound m :=
      add_le_add (Finset.sum_le_sum fun i _ => hn i)
        (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hf i j)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end FivePointEnergy.Tasks.G2.Task_G2_5.Quadratic
