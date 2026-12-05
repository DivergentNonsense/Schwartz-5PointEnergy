module

public import FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.PairInterval
import all FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.PairInterval

/-! Supporting tangents for ten pair energies, coupled by a weighted Gram inequality. -/

open scoped BigOperators InnerProductSpace

@[expose] public section

namespace FivePointEnergy.Tasks.G6.WeightedGram

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open Batches.g4_root0_0022020.PairInterval

/-- The off-diagonal weighted sum is bounded by the five diagonal entries. -/
theorem gram_nonneg (X : Config 5) (w : Fin 5 → ℝ) :
    0 ≤ ∑ i, w i ^ 2 + sumPairs (fun i j =>
      w i * w j * (2 - chordSq (X i) (X j))) := by
  have h := real_inner_self_nonneg (x := ∑ i, w i • (X i : E3))
  have per (i j : Fin 5) : 2 - chordSq (X i) (X j) = 2 * ⟪(X i : E3), (X j : E3)⟫_ℝ := by
    rw [chordSq, dist_eq_norm, norm_sub_sq_real, SphericalGeometry.sphere_norm,
      SphericalGeometry.sphere_norm]
    ring
  simp_rw [per]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right] at h
  norm_num [sumPairs, Fin.sum_univ_succ, real_inner_self_eq_norm_sq,
    SphericalGeometry.sphere_norm] at h ⊢
  simp only [PiLp.inner_apply, Fin.sum_univ_three, Real.inner_apply] at h ⊢
  linarith only [h]

/-- A dyadic approximation to the minimum of F(u) − a*u. The certificate
    is sound for any contact, so bisection only chooses a tighter tangent. -/
def contactGrid (p : PotentialId) (a : ℚ) : ℕ → ℕ → ℕ → ℕ
  | 0, l, _ => l
  | n + 1, l, h =>
    let m := (l + h) / 2
    if slopeQ p ((m : ℚ) / 64) < a then contactGrid p a n (m + 1) h
    else contactGrid p a n l m

def contact (p : PotentialId) (a : ℚ) (d : Interval) : ℚ :=
  max 0 (max d.1 (min d.2 ((contactGrid p a 8 0 256 : ℕ) / (64 : ℚ))))

def entryLower (p : PotentialId) (d : Interval) (a : ℚ) : ℚ :=
  let t := contact p a d
  let s := slopeQ p t
  valueQ p t - s*t + min ((s-a)*d.1) ((s-a)*d.2) + 2*a

def check (p : PotentialId) (b : Block) (w : Fin 5 → ℚ) : Bool :=
  decide (tbpQ p < sumPairs (fun i j => entryLower p (pairBounds b i j) (w i * w j)) -
    ∑ i, w i ^ 2)

private theorem entry_le (p : PotentialId) (d : Interval) (a : ℚ) {u : ℝ}
    (hu : 0 ≤ u) (hl : (d.1 : ℝ) ≤ u) (hr : u ≤ (d.2 : ℝ)) :
    (entryLower p d a : ℝ) ≤ p.potential (4-u) - (a : ℝ) * (u-2) := by
  let t := contact p a d
  have ht : (0 : ℝ) ≤ (t : ℝ) := Rat.cast_nonneg.mpr (le_max_left _ _)
  have htang := PairTangent.tangent p ht hu
  have hc := Batches.g4_root0_0022020.PairInterval.contact p (t : ℝ)
  have hm : min ((slopeQ p t - a : ℚ) * d.1 : ℚ) ((slopeQ p t - a) * d.2) ≤
      ((slopeQ p t : ℝ) - a) * u := by
    push_cast
    rcases le_or_gt 0 ((slopeQ p t : ℝ) - a) with hs | hs
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hl hs)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hr hs.le)
  change ((valueQ p t - slopeQ p t * t +
    min ((slopeQ p t - a)*d.1) ((slopeQ p t - a)*d.2) + 2*a : ℚ) : ℝ) ≤ _
  push_cast at hm ⊢
  rw [value_cast, slope_cast] at ⊢
  rw [slope_cast] at hm
  linarith only [hc, htang, hm]

theorem sound (p : PotentialId) {b : Block} {w : Fin 5 → ℚ} (h : check p b w = true) :
    StrictOnBlock p b := by
  intro x hx _
  let X := avatar (parametersOf x)
  have hi (i j : Fin 5) := entry_le p (pairBounds b i j) (w i * w j)
    (sub_nonneg.mpr (chordSq_le_four (X i) (X j))) (pairBounds_mem hx i j).1 (pairBounds_mem hx i j).2
  simp only [sub_sub_cancel, Rat.cast_mul] at hi
  have hsum : sumPairs (fun i j => (entryLower p (pairBounds b i j) (w i * w j) : ℝ)) ≤
      energy p.potential X - sumPairs (fun i j => (w i : ℝ) * (w j : ℝ) * (2-chordSq (X i) (X j))) := by
    rw [sumPairs_eq, energy, sumPairs_eq, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro j _
    split_ifs
    · linarith only [hi i j]
    · simp
  have hq := Rat.cast_lt (K := ℝ) |>.mpr (of_decide_eq_true h)
  change (tbpQ p : ℝ) < ((sumPairs (fun i j => entryLower p (pairBounds b i j) (w i * w j)) -
      ∑ i, w i ^ 2 : ℚ) : ℝ) at hq
  simp only [tbp_cast, Rat.cast_sub, Rat.cast_sum, Rat.cast_pow, sumPairs, Rat.cast_add] at hq
  have hg := gram_nonneg X (fun i => (w i : ℝ))
  unfold sumPairs at hg hsum
  change energy p.potential tbp < energy p.potential X
  linarith only [hq, hsum, hg]

end FivePointEnergy.Tasks.G6.WeightedGram
