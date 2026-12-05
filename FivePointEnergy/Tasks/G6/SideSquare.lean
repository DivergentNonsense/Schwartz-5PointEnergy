module

public import FivePointEnergy.Tasks.G6.RightStrip
import FivePointEnergy.Tasks.G6.Task_G6_4
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two chart points with the same signed coordinate at least one and second
coordinates of one sign have squared chord at most 4/5 on the G6 domain. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.SideSquare

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

private def oriented {α : Type*} [Neg α] (neg : Bool) (x : α) : α :=
  if neg then -x else x

def interval (neg : Bool) (lo hi : ℚ) : ℚ × ℚ :=
  if neg then (-hi, -lo) else (lo, hi)

/-- Subrectangle of a signed coordinate permutation of the strip [1,2] × [0,2]. -/
def inside (swap majorNeg minorNeg : Bool) (r : Rect) : Bool :=
  let x := if swap then (r.ylo, r.yhi) else (r.xlo, r.xhi)
  let y := if swap then (r.xlo, r.xhi) else (r.ylo, r.yhi)
  let a := interval majorNeg x.1 x.2
  let c := interval minorNeg y.1 y.2
  decide (1 ≤ a.1 ∧ a.2 ≤ 2 ∧ 0 ≤ c.1 ∧ c.2 ≤ 2)

private theorem interval_sound {lo hi a b : ℚ} {x : ℝ} {neg : Bool}
    (hx : (lo : ℝ) ≤ x ∧ x ≤ (hi : ℝ))
    (ha : a ≤ (interval neg lo hi).1) (hb : (interval neg lo hi).2 ≤ b) :
    (a : ℝ) ≤ oriented neg x ∧ oriented neg x ≤ (b : ℝ) := by
  cases neg <;> simp [interval, oriented] at *
  · exact ⟨(Rat.cast_le.mpr ha).trans hx.1, hx.2.trans (Rat.cast_le.mpr hb)⟩
  · have h₁ := (Rat.cast_le (K := ℝ)).mpr ha
    have h₂ := (Rat.cast_le (K := ℝ)).mpr hb
    push_cast at h₁ h₂
    constructor <;> linarith [hx.1, hx.2]

private def coords (swap a c : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  (oriented a (if swap then p.2 else p.1), oriented c (if swap then p.1 else p.2))

private theorem inside_sound {swap a c : Bool} {r : Rect} {p : ℝ × ℝ}
    (h : inside swap a c r = true) (hp : r.Contains p) :
    let z := coords swap a c p
    (1 ≤ z.1 ∧ z.1 ≤ 2) ∧ (0 ≤ z.2 ∧ z.2 ≤ 2) := by
  obtain ⟨xl, xh, yl, yh⟩ := hp
  cases swap <;> simp only [inside, Bool.false_eq_true, ite_false, ite_true,
    decide_eq_true_eq] at h <;> rcases h with ⟨hl,hu,hl',hu'⟩
  · exact ⟨by simpa [coords] using interval_sound ⟨xl,xh⟩ hl hu,
      by simpa [coords] using interval_sound ⟨yl,yh⟩ hl' hu'⟩
  · exact ⟨by simpa [coords] using interval_sound ⟨yl,yh⟩ hl hu,
      by simpa [coords] using interval_sound ⟨xl,xh⟩ hl' hu'⟩

private def den (p : ℝ × ℝ) := 1 + p.1 ^ 2 + p.2 ^ 2
private def distNum (p q : ℝ × ℝ) := 4 * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

private theorem den_coords (swap a c : Bool) (p : ℝ × ℝ) :
    den (coords swap a c p) = den p := by
  cases swap <;> cases a <;> cases c <;> simp [den, coords, oriented] <;> ring

private theorem distNum_coords (swap a c : Bool) (p q : ℝ × ℝ) :
    distNum (coords swap a c p) (coords swap a c q) = distNum p q := by
  cases swap <;> cases a <;> cases c <;> simp [distNum, coords, oriented] <;> ring

private theorem ordered_chord (u v : ℝ × ℝ)
    (hu : 1 ≤ u.1 ∧ u.1 ≤ 2) (hv : 1 ≤ v.1)
    (hs : 0 ≤ u.2) (hst : u.2 ≤ v.2) (hn : v.1^2 + v.2^2 ≤ 9/4) :
    distNum u v ≤ (4/5 : ℝ) * (den u * den v) := by
  have ha := RightStrip.axis_chord_bound hu.1 hu.2 hv hn
  have hb := mul_nonneg hs (show 0 ≤ 2*v.2-u.2 by linarith)
  have hc := mul_nonneg (sq_nonneg u.2) (show 0 ≤ 1 + (v.1^2+v.2^2) by positivity)
  unfold distNum den
  nlinarith only [ha,hb,hc]

private theorem scaled_chord_le (u v : ℝ × ℝ)
    (hu : (1 ≤ u.1 ∧ u.1 ≤ 2) ∧ (0 ≤ u.2 ∧ u.2 ≤ 2))
    (hv : (1 ≤ v.1 ∧ v.1 ≤ 2) ∧ (0 ≤ v.2 ∧ v.2 ≤ 2))
    (hnu : den u ≤ 1 + 9/4) (hnv : den v ≤ 1 + 9/4) :
    distNum u v ≤ (4/5 : ℝ) * (den u * den v) := by
  unfold den at hnu hnv
  rcases le_total u.2 v.2 with h | h
  · exact ordered_chord u v hu.1 hv.1.1 hu.2.1 h (by linarith only [hnv])
  · have ht := ordered_chord v u hv.1 hu.1.1 hv.2.1 h (by linarith only [hnu])
    unfold distNum at ht ⊢
    rw [mul_comm (den v) (den u)] at ht
    nlinarith only [ht]

/-- The target domain supplies the finite chart radius bound for both points. -/
theorem chord_bound {b : Block} {x : Configuration} (hx : Contains b x)
    (hΩ : parametersOf x ∈ omegaStar) {i j : Fin 3} {swap a c : Bool}
    (hi : inside swap a c (b i.succ) = true) (hj : inside swap a c (b j.succ) = true) :
    chordSq (avatar (parametersOf x) i.succ.castSucc)
      (avatar (parametersOf x) j.succ.castSucc) ≤ 4/5 := by
  obtain ⟨_, hnorm, _⟩ := hΩ
  have ht (k : Fin 3) : den (coords swap a c (x k.succ)) ≤ 1 + 9/4 := by
    rw [den_coords]
    have hc := (hnorm k).2
    have hsq := plane_norm_sq (parametersOf x k.succ)
    change ‖parametersOf x k.succ‖^2 = (x k.succ).1^2 + (x k.succ).2^2 at hsq
    unfold den
    nlinarith [norm_nonneg (parametersOf x k.succ)]
  have h := scaled_chord_le _ _ (inside_sound hi (hx i.succ)) (inside_sound hj (hx j.succ))
    (ht i) (ht j)
  rw [distNum_coords, den_coords, den_coords] at h
  rw [avatar_castSucc, avatar_castSucc, chordSq_inverseStereo, dist_eq_norm, plane_sub_norm_sq,
    plane_norm_sq, plane_norm_sq]
  change distNum (x i.succ) (x j.succ) /
    ((1 + ((x i.succ).1^2 + (x i.succ).2^2)) *
      (1 + ((x j.succ).1^2 + (x j.succ).2^2))) ≤ 4/5
  have hden : 0 < den (x i.succ) * den (x j.succ) := by unfold den; positivity
  simpa only [den, add_assoc] using (div_le_iff₀ hden).mpr h

/-- Any two of the three radius-bounded chart points in one signed side strip. -/
def check (_p : PotentialId) (b : Block) : Bool := decide
  (∃ i j : Fin 3, i < j ∧ ∃ swap a c : Bool,
    inside swap a c (b i.succ) = true ∧ inside swap a c (b j.succ) = true)

theorem sound (p : PotentialId) {b : Block} (h : check p b = true) : StrictOnBlock p b := by
  obtain ⟨i, j, hij, swap, a, c, hi, hj⟩ := of_decide_eq_true h
  intro x hx hd
  exact PairTangent.energy_gt_of_short_pair p
    (i := i.succ.castSucc) (j := j.succ.castSucc) (Nat.succ_lt_succ hij)
    (chord_bound hx (Task_G6_4.domain_subset_omegaStar p hd) hi hj)

end FivePointEnergy.Tasks.G6.SideSquare
