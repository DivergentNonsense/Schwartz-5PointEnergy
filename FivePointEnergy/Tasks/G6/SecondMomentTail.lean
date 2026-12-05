module

public import FivePointEnergy.Tasks.G6.SquareMoment
import all FivePointEnergy.Tasks.G6.PairTangent
import all FivePointEnergy.Tasks.G6.NorthPairs
import FivePointEnergy.Tasks.G6.Task_G6_4
import all FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.PairInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Analytic tails from a distinguished north-pole pair and the quadratic minimum. -/

open scoped BigOperators

@[expose] public section

namespace FivePointEnergy.Tasks.G6.SecondMomentTail

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6 SquareMoment

private theorem energy_sub_const (X : Config 5) (F : ℝ → ℝ) (c : ℝ) :
    energy (fun d => F d - c) X = energy F X - 10 * c := by
  have split (i j : Fin 5) :
      (if i < j then F (chordSq (X i) (X j)) - c else 0) =
        (if i < j then F (chordSq (X i) (X j)) else 0) - (if i < j then c else 0) := by
    split_ifs <;> simp
  have count : (∑ i : Fin 5, ∑ j : Fin 5, if i < j then c else 0) = 10 * c := by
    change energy (fun _ => c) tbp = _
    rw [energy_tbp]
    ring
  unfold energy
  simp_rw [split, Finset.sum_sub_distrib]
  rw [count]

private noncomputable def pairGap (p : PotentialId) (t d : ℝ) : ℝ :=
  p.potential d - slope p t * G 2 d - (p.potential (4 - t) - slope p t * t ^ 2)

private theorem pairGap_nonneg (p : PotentialId) (hp : supported p = true) {t d : ℝ}
    (ht : 0 ≤ t) (hd : d ≤ 4) : 0 ≤ pairGap p t d := by
  have hs := support_quad p hp ht (sub_nonneg.mpr hd)
  rw [sub_sub_cancel] at hs
  unfold pairGap G
  linarith only [hs]

private theorem pairGap_at_le (p : PotentialId) (hp : supported p = true) {t a d : ℝ}
    (ht : 0 ≤ t) (hta : t ≤ a) (hau : a ≤ 4 - d) : pairGap p t (4 - a) ≤ pairGap p t d := by
  have hm := mul_nonneg (sub_nonneg.mpr (slope_mono p ht hta))
    (sub_nonneg.mpr (pow_le_pow_left₀ (ht.trans hta) hau 2))
  have hs := support_quad p hp (ht.trans hta) (ht.trans (hta.trans hau))
  rw [sub_sub_cancel] at hs
  simp only [pairGap, G, sub_sub_cancel]
  nlinarith only [hm, hs]

private theorem energy_of_pair_gaps (p : PotentialId) (X : Config 5) {t a n : ℝ}
    (ht : 0 ≤ t) (hpair : n * pairGap p t (4 - a) ≤ energy (pairGap p t) X) :
    27 * slope p t + n * (p.potential (4 - a) - slope p t * a ^ 2) +
      (10 - n) * (p.potential (4 - t) - slope p t * t ^ 2) ≤ energy p.potential X := by
  unfold pairGap at hpair
  rw [energy_sub_const, residual_energy2] at hpair
  simp only [G, sub_sub_cancel] at hpair
  have hmoment := mul_le_mul_of_nonneg_left (second_moment X) (slope_nonneg p ht)
  nlinarith only [hpair, hmoment]

/-- Separate the distinguished pair from the other nine moment-two residuals. -/
theorem energy_ge_pair (p : PotentialId) (hp : supported p = true) {X : Config 5}
    {i j : Fin 5} (hij : i < j) {t a : ℝ} (ht : 0 ≤ t) (hta : t ≤ a)
    (hau : a ≤ 4 - chordSq (X i) (X j)) :
    27 * slope p t + (p.potential (4 - a) - slope p t * a ^ 2) +
        9 * (p.potential (4 - t) - slope p t * t ^ 2) ≤ energy p.potential X := by
  have h := PairTangent.pair_le_energy X hij (pairGap p t) (fun _ => pairGap_nonneg p hp ht)
  simpa only [one_mul, show (10 : ℝ) - 1 = 9 by norm_num] using
    energy_of_pair_gaps p X (n := 1) ht (by rw [one_mul]; exact (pairGap_at_le p hp ht hta hau).trans h)

private theorem energy_gt_of_x (p : PotentialId) {q : Parameters} {t c : ℝ}
    (hp : supported p = true) (ht : 0 ≤ t) (hc : 0 ≤ c) (hx : c ≤ q 0 0)
    (hta : t ≤ 4 - 4 / (1 + c ^ 2))
    (hbound : let a := 4 - 4 / (1 + c ^ 2)
      energy p.potential tbp < 27 * slope p t +
        (p.potential (4 - a) - slope p t * a ^ 2) +
        9 * (p.potential (4 - t) - slope p t * t ^ 2)) :
    energy p.potential tbp < energy p.potential (avatar q) :=
  hbound.trans_le (energy_ge_pair p hp (i := 0) (j := 4) (by decide) ht hta (PairTangent.north_pair hc hx))

theorem energy_g3_gt_of_x (q : Parameters) (hx : 13 / 8 ≤ q 0 0) :
    energy PotentialId.g3.potential tbp < energy PotentialId.g3.potential (avatar q) := by
  apply energy_gt_of_x .g3 (t := 7 / 5) (c := 13 / 8) <;>
    first | exact hx | norm_num [supported, SquareMoment.slope, energy_tbp,
      PotentialId.potential, Contracts.Auxiliary.potential, G]

theorem energy_g4_gt_of_x (q : Parameters) (hx : 3 / 2 ≤ q 0 0) :
    energy PotentialId.g4.potential tbp < energy PotentialId.g4.potential (avatar q) := by
  apply energy_gt_of_x .g4 (t := 3 / 2) (c := 3 / 2) <;>
    first | exact hx | norm_num [supported, SquareMoment.slope, energy_tbp,
      PotentialId.potential, Contracts.Auxiliary.potential, G]

theorem energy_g6_gt_of_x (q : Parameters) (hx : 43 / 32 ≤ q 0 0) :
    energy PotentialId.g6.potential tbp < energy PotentialId.g6.potential (avatar q) := by
  apply energy_gt_of_x .g6 (t := 3 / 2) (c := 43 / 32) <;>
    first | exact hx | norm_num [supported, SquareMoment.slope, energy_tbp,
      PotentialId.potential, Contracts.Auxiliary.potential, G]

theorem energy_g10Sharp_gt_of_x (q : Parameters) (hx : 39 / 32 ≤ q 0 0) :
    energy PotentialId.g10Sharp.potential tbp < energy PotentialId.g10Sharp.potential (avatar q) := by
  apply energy_gt_of_x .g10Sharp (t := 3 / 2) (c := 39 / 32) <;>
    first | exact hx | norm_num [supported, SquareMoment.slope, energy_tbp,
      PotentialId.potential, Contracts.Auxiliary.potential, G]

/-- Squared radius that makes the two north-pole pairs sufficient for comparison. -/
def twoNorthCutoff : PotentialId → ℚ
  | .g3 => 55 / 32
  | .g4 => 25 / 16
  | .g5Flat => 0
  | .g6 => 45 / 32
  | .g10Sharp => 41 / 32
  | .g10SharpSharp => 21 / 16

private theorem north_base_of_norm {q : Parameters} {i : Fin 4} {c : ℝ}
    (hc : 0 ≤ c) (h : c ≤ ‖q i‖ ^ 2) :
    4 - 4 / (1 + c) ≤ 4 - chordSq ((avatar q) i.castSucc) ((avatar q) (Fin.last 4)) := by
  rw [avatar_castSucc, avatar_last, chordSq_inverseStereo_northPole]
  apply sub_le_sub_left
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (add_le_add le_rfl h)

private theorem energy_ge_two_north (p : PotentialId) (hp : supported p = true)
    (q : Parameters) (j : Fin 3) {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hi : c ≤ ‖q j.succ‖ ^ 2) (h0 : c ≤ ‖q 0‖ ^ 2)
    (hta : t ≤ 4 - 4 / (1 + c)) :
    let a := 4 - 4 / (1 + c)
    27 * slope p t + 2 * (p.potential (4 - a) - slope p t * a ^ 2) +
        8 * (p.potential (4 - t) - slope p t * t ^ 2) ≤ energy p.potential (avatar q) := by
  have hl := pairGap_at_le p hp ht hta (north_base_of_norm hc hi)
  have hr := pairGap_at_le p hp ht hta (north_base_of_norm hc h0)
  change _ ≤ pairGap p t (chordSq (avatar q j.succ.castSucc) (avatar q 4)) at hl
  change _ ≤ pairGap p t (chordSq (avatar q 0) (avatar q 4)) at hr
  have h := NorthPairs.two_le_energy (avatar q) (pairGap p t) j (fun _ => pairGap_nonneg p hp ht)
  simpa only [show (10 : ℝ) - 2 = 8 by norm_num] using
    energy_of_pair_gaps p (avatar q) (n := 2) ht (by linarith only [hl, hr, h])

/-- If any non-axis point meets the squared-radius cutoff, the normalized axis
point does as well and the two north-pole pairs force strict comparison. -/
theorem energy_gt_of_two_north (p : PotentialId) (hp : supported p = true)
    (q : Parameters) (j : Fin 3) (hΩ : q ∈ omegaStar)
    (hi : (twoNorthCutoff p : ℝ) ≤ ‖q j.succ‖ ^ 2) :
    energy p.potential tbp < energy p.potential (avatar q) := by
  have h0 := hi.trans (pow_le_pow_left₀ (norm_nonneg _) (hΩ.2.1 j).1 2)
  cases p <;> simp [supported] at hp
  case g3 =>
    exact lt_of_lt_of_le (by norm_num [twoNorthCutoff, SquareMoment.slope, energy_tbp, PotentialId.potential, G])
      (energy_ge_two_north .g3 (by decide) q j (t := 13 / 10) (by norm_num)
        (by norm_num [twoNorthCutoff]) hi h0 (by norm_num [twoNorthCutoff]))
  case g4 =>
    exact lt_of_lt_of_le (by norm_num [twoNorthCutoff, SquareMoment.slope, energy_tbp, PotentialId.potential,
      Contracts.Auxiliary.potential, G])
      (energy_ge_two_north .g4 (by decide) q j (t := 7 / 5) (by norm_num)
        (by norm_num [twoNorthCutoff]) hi h0 (by norm_num [twoNorthCutoff]))
  case g6 =>
    exact lt_of_lt_of_le (by norm_num [twoNorthCutoff, SquareMoment.slope, energy_tbp, PotentialId.potential,
      Contracts.Auxiliary.potential, G])
      (energy_ge_two_north .g6 (by decide) q j (t := 7 / 5) (by norm_num)
        (by norm_num [twoNorthCutoff]) hi h0 (by norm_num [twoNorthCutoff]))
  case g10Sharp =>
    exact lt_of_lt_of_le (by norm_num [twoNorthCutoff, SquareMoment.slope, energy_tbp, PotentialId.potential,
      Contracts.Auxiliary.potential, G])
      (energy_ge_two_north .g10Sharp (by decide) q j (t := 3 / 2) (by norm_num)
        (by norm_num [twoNorthCutoff]) hi h0 (by norm_num [twoNorthCutoff]))
  case g10SharpSharp =>
    exact lt_of_lt_of_le (by norm_num [twoNorthCutoff, SquareMoment.slope, energy_tbp, PotentialId.potential,
      Contracts.Auxiliary.potential, G])
      (energy_ge_two_north .g10SharpSharp (by decide) q j (t := 3 / 2) (by norm_num)
        (by norm_num [twoNorthCutoff]) hi h0 (by norm_num [twoNorthCutoff]))

open FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020

/-- Closed-box test for the two north-pole pairs. -/
def checkTwoNorth (p : PotentialId) (b : Block) : Bool :=
  supported p && decide (∃ j : Fin 3, twoNorthCutoff p ≤ (PairInterval.normBounds (b j.succ)).1)

theorem soundTwoNorth {p : PotentialId} {b : Block} (h : checkTwoNorth p b = true) :
    StrictOnBlock p b := by
  simp only [checkTwoNorth, Bool.and_eq_true] at h
  obtain ⟨j, hj⟩ := of_decide_eq_true h.2
  intro x hx hd
  apply energy_gt_of_two_north p h.1 (parametersOf x) j (Task_G6_4.domain_subset_omegaStar p hd)
  exact (Rat.cast_le.mpr hj).trans (PairInterval.normBounds_mem (hx j.succ)).1

end FivePointEnergy.Tasks.G6.SecondMomentTail
