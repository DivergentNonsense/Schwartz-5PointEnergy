module

public import FivePointEnergy.Tasks.G6.PairTangent
import FivePointEnergy.Tasks.G6.Task_G6_4
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The two pole pairs above an outer chart square. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.NorthPairs

open scoped BigOperators
open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6 PairTangent

private theorem two_le_energy (X : Config 5) (F : ℝ → ℝ) (j : Fin 3)
    (hF : ∀ d, d ≤ 4 → 0 ≤ F d) :
    F (chordSq (X 0) (X 4)) + F (chordSq (X j.succ.castSucc) (X 4)) ≤ energy F X := by
  let f (i k : Fin 5) := if i < k then F (chordSq (X i) (X k)) else 0
  have hf (i k : Fin 5) : 0 ≤ f i k := by
    dsimp [f]
    split
    · exact hF _ (chordSq_le_four _ _)
    · exact le_rfl
  have hrow (i : Fin 5) := Finset.single_le_sum (fun k _ => hf i k) (Finset.mem_univ 4)
  have hj : (0 : Fin 5) ≠ j.succ.castSucc := by intro h; have := congrArg Fin.val h; simp at this
  have hlt : j.succ.castSucc < (4 : Fin 5) := j.succ.isLt
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({0, j.succ.castSucc} : Finset (Fin 5)))
    (f := fun i => ∑ k, f i k) (fun i _ _ => Finset.sum_nonneg (fun k _ => hf i k))
  rw [Finset.sum_pair hj] at hsum
  apply le_trans _ hsum
  simpa only [f, ite_eq_left (show (0 : Fin 5) < 4 by decide), ite_eq_left hlt] using add_le_add (hrow 0) (hrow j.succ.castSucc)

private theorem lb {q : Parameters} {i : Fin 4} (hi : 2 ≤ ‖q i‖ ^ 2) :
    (8 / 3 : ℝ) ≤ 4 - chordSq ((avatar q) i.castSucc) ((avatar q) (Fin.last 4)) := by
  rw [avatar_castSucc, avatar_last, chordSq_inverseStereo_northPole]
  have h : 4 / (1 + ‖q i‖ ^ 2) ≤ (4 / 3 : ℝ) := by
    apply (div_le_iff₀ (by positivity)).2
    linarith only [hi]
  linarith only [h]

private theorem bound (p : PotentialId) (q : Parameters) (j : Fin 3) (b : ℝ)
    (hi : 2 ≤ ‖q j.succ‖ ^ 2) (h0 : 2 ≤ ‖q 0‖ ^ 2)
    (hb : 0 ≤ b) (hs : 0 ≤ slope p b) (hd : slope p b ≤ slope p (8/3))
    (hcal : energy p.potential tbp <
      15 * slope p b - 8 * offset p b +
      2 * ((slope p (8/3) - slope p b) * (8/3) - offset p (8/3))) :
    energy p.potential tbp < energy p.potential (avatar q) := by
  let X := avatar q
  let R := fun z => p.potential z - slope p b * G 1 z + offset p b
  have hn (d : ℝ) (h : d ≤ 4) : 0 ≤ R d := by
    have ht := tangent p hb (sub_nonneg.mpr h)
    simp only [sub_sub_cancel] at ht
    dsimp [R, G]
    linarith only [ht]
  have hp := two_le_energy X R j hn
  unfold R at hp
  rw [residual_energy] at hp
  have one (i : Fin 4) (hh : 2 ≤ ‖q i‖ ^ 2) :
      (slope p (8/3) - slope p b) * (8/3) - offset p (8/3) ≤
      p.potential (chordSq (X i.castSucc) (X 4)) - slope p b * G 1 (chordSq (X i.castSucc) (X 4)) := by
    let d := chordSq (X i.castSucc) (X 4)
    have ht := tangent p (b := 8/3) (by norm_num) (sub_nonneg.mpr (chordSq_le_four (X i.castSucc) (X 4)))
    rw [sub_sub_cancel] at ht
    have hm := mul_le_mul_of_nonneg_left (lb hh) (sub_nonneg.mpr hd)
    change _ ≤ (slope p (8/3) - slope p b) * (4 - d) at hm
    change slope p (8/3) * (4 - d) - _ ≤ p.potential d at ht
    change _ ≤ p.potential d - slope p b * (4 - d)^1
    rw [pow_one]
    linarith only [ht, hm]
  have hl : 15 ≤ energy (G 1) X := by rw [energy_G1_eq]; norm_num
  have a := one 0 h0
  change _ ≤ p.potential (chordSq (X 0) (X 4)) - slope p b * G 1 (chordSq (X 0) (X 4)) at a
  change energy p.potential tbp < energy p.potential X
  linarith only [a, one j.succ hi, hp, hcal, mul_le_mul_of_nonneg_left hl hs]

/-- The folded pair bound, including the negative linear coefficient of the flat potential. -/
theorem energy_gt (p : PotentialId) (q : Parameters) (j : Fin 3)
    (hΩ : q ∈ omegaStar) (hi : 2 ≤ ‖q j.succ‖ ^ 2) :
    energy p.potential tbp < energy p.potential (avatar q) := by
  have h0 := hi.trans (pow_le_pow_left₀ (norm_nonneg _) (hΩ.2.1 j).1 2)
  cases p
  case g5Flat => apply bound _ q j (3/2) hi h0 <;> norm_num [PairTangent.slope, offset, PotentialId.tbpEnergy_eq]
  all_goals apply bound _ q j (6/5) hi h0 <;> norm_num [PairTangent.slope, offset, PotentialId.tbpEnergy_eq]

def away (lo hi : ℚ) : Prop := 1 ≤ lo ∨ hi ≤ -1
instance (lo hi : ℚ) : Decidable (away lo hi) := by unfold away; infer_instance

/-- Some finite chart component lies in a closed outer corner. -/
def check (b : Block) : Bool := decide (∃ j : Fin 3,
  away (b j.succ).xlo (b j.succ).xhi ∧ away (b j.succ).ylo (b j.succ).yhi)

private theorem sq_one {lo hi : ℚ} {x : ℝ} (h : away lo hi)
    (hl : lo ≤ x) (hh : x ≤ hi) : 1 ≤ x ^ 2 := by
  rcases h with h | h
  · have h' : (1 : ℝ) ≤ lo := by exact_mod_cast h
    nlinarith only [mul_nonneg (sub_nonneg.mpr (h'.trans hl)) (show 0 ≤ x + 1 by linarith)]
  · have h' : (hi : ℝ) ≤ -1 := by exact_mod_cast h
    nlinarith only [mul_nonneg (show 0 ≤ -1-x by linarith) (show 0 ≤ 1-x by linarith)]

theorem sound (p : PotentialId) {b : Block} (h : check b = true) : StrictOnBlock p b := by
  unfold check at h
  obtain ⟨j, ax, ay⟩ := of_decide_eq_true h
  intro x hx hd
  apply energy_gt p _ j (Task_G6_4.domain_subset_omegaStar p hd)
  rw [plane_norm_sq]
  have hj := hx j.succ
  exact (by linarith only [sq_one ax hj.1 hj.2.1, sq_one ay hj.2.2.1 hj.2.2.2] :
    2 ≤ (x j.succ).1 ^ 2 + (x j.succ).2 ^ 2)

end FivePointEnergy.Tasks.G6.NorthPairs
