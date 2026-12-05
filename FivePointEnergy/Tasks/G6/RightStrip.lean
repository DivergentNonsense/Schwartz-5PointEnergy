module

public import FivePointEnergy.Tasks.G6.PairTangent
import FivePointEnergy.Tasks.G6.Task_G6_4
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Closed right-hand strips of the normalized stereographic chart. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.RightStrip

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

/-- Cross-multiplied bound between an axis point and a point in the same right strip. -/
theorem axis_chord_bound {r a b : ℝ} (h1 : 1 ≤ r) (h2 : r ≤ 2) (hx : 1 ≤ a)
    (hmax : a ^ 2 + b ^ 2 ≤ 9 / 4) :
    5 * ((r - a) ^ 2 + b ^ 2) ≤ (1 + r ^ 2) * (1 + (a ^ 2 + b ^ 2)) := by
  have hr2 : r ^ 2 ≤ 4 := by nlinarith
  have hc := mul_nonneg (sub_nonneg.mpr hr2) (sub_nonneg.mpr hmax)
  have hm := mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h1)
  have hp := mul_nonneg (show 0 ≤ r by linarith) (sub_nonneg.mpr hx)
  nlinarith only [hc, hm, hp, h1]

/-- If one of the last three points is in the strip x ≥ 1, its squared chord to the
first point is at most 4/5 on the ordinary mother root. -/
theorem short_chord {q : Parameters} (j : Fin 3) (hΩ : q ∈ omegaStar)
    (h2 : q 0 0 ≤ 2) (hx : 1 ≤ q j.succ 0) :
    chordSq (avatar q ((0 : Fin 4).castSucc)) (avatar q j.succ.castSucc) ≤ 4 / 5 := by
  obtain ⟨_, hnorm, _, _, _, hr, _, hzero⟩ := hΩ
  obtain ⟨hord, hcap⟩ := hnorm j
  have hq := plane_norm_sq (q j.succ)
  have hq0 := plane_norm_sq (q 0)
  rw [hzero] at hq0
  have hnorm0 : ‖q 0‖ = q 0 0 := by
    nlinarith [norm_nonneg (q 0)]
  have hn : 1 ≤ ‖q j.succ‖ ^ 2 := by nlinarith [sq_nonneg (q j.succ 1)]
  have h1 : 1 ≤ q 0 0 := by rw [hnorm0] at hord; nlinarith [norm_nonneg (q j.succ)]
  have hmax : ‖q j.succ‖ ^ 2 ≤ 9 / 4 := by nlinarith [norm_nonneg (q j.succ)]
  have haxis := axis_chord_bound h1 h2 hx (hq ▸ hmax)
  rw [avatar_castSucc, avatar_castSucc, chordSq_inverseStereo, dist_eq_norm, plane_sub_norm_sq,
    hzero, hnorm0, div_le_iff₀ (by positivity)]
  rw [hq]
  nlinarith only [haxis]

/-- Finite membership test for the union of the three closed strips inside x₀ ≤ 2. -/
def check (b : Block) : Bool :=
  decide ((b 0).xhi ≤ 2 ∧ ∃ j : Fin 3, 1 ≤ (b j.succ).xlo)

theorem sound (p : PotentialId) {b : Block} (h : check b = true) : StrictOnBlock p b := by
  obtain ⟨h2, j, hj⟩ := of_decide_eq_true h
  intro x hx hdom
  have hu : (x 0).1 ≤ 2 := (hx 0).2.1.trans (by exact_mod_cast h2)
  have hl : (1 : ℝ) ≤ (x j.succ).1 := le_trans (by exact_mod_cast hj) (hx j.succ).1
  exact PairTangent.energy_gt_of_short_pair p
    (i := (0 : Fin 4).castSucc) (j := j.succ.castSucc)
    (show (0 : ℕ) < j.val + 1 by omega)
    (short_chord j (Task_G6_4.domain_subset_omegaStar p hdom) hu hl)

end FivePointEnergy.Tasks.G6.RightStrip
