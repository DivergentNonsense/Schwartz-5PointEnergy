module

public import FivePointEnergy.Tasks.G6.PairTangent
import FivePointEnergy.Tasks.G6.Task_G6_4
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Four distinguished pairs when two finite chart points have a common
signed coordinate at least one.  Their four complementary squared chords
sum to at least 79/8, regardless of the other chart coordinates. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.CommonSide

open scoped BigOperators InnerProductSpace
open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6 PairTangent

private noncomputable def t (X : Config 5) (i j : Fin 5) := 4 - chordSq (X i) (X j)

private theorem four_le_energy (X : Config 5) (F : ℝ → ℝ) {i j : Fin 3} (hij : i < j)
    (hn : ∀ d, d ≤ 4 → 0 ≤ F d) :
    F (chordSq (X 0) (X 4)) + F (chordSq (X i.succ.castSucc) (X 4)) +
    F (chordSq (X j.succ.castSucc) (X 4)) +
    F (chordSq (X i.succ.castSucc) (X j.succ.castSucc)) ≤ energy F X := by
  let f (a k : Fin 5) := if a < k then F (chordSq (X a) (X k)) else 0
  have hf (a k : Fin 5) : 0 ≤ f a k := by
    dsimp [f]
    split
    · exact hn _ (chordSq_le_four _ _)
    · exact le_rfl
  let I := i.succ.castSucc
  let J := j.succ.castSucc
  have hI : I < (4 : Fin 5) := i.succ.isLt
  have hJ : J < (4 : Fin 5) := j.succ.isLt
  have hIJ : I < J := Nat.succ_lt_succ hij
  have hzI : (0 : Fin 5) < I := Nat.zero_lt_succ _
  have hzJ : (0 : Fin 5) < J := Nat.zero_lt_succ _
  have hrows := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({0,I,J} : Finset (Fin 5)))
    (f := fun a => ∑ k, f a k) (fun a _ _ => Finset.sum_nonneg fun k _ => hf a k)
  have hirow := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({J,4} : Finset (Fin 5))) (f := f I) (fun k _ _ => hf I k)
  have hrow (a : Fin 5) := Finset.single_le_sum (fun k _ => hf a k) (Finset.mem_univ 4)
  simp only [Finset.sum_insert (show 0 ∉ ({I,J} : Finset (Fin 5)) by
    simp [hzI.ne, hzJ.ne]), Finset.sum_pair hIJ.ne] at hrows
  rw [Finset.sum_pair hJ.ne] at hirow
  change _ ≤ ∑ a, ∑ k, f a k
  apply le_trans _ hrows
  have hz := hrow 0
  have hj := hrow J
  simp only [f, ite_eq_left (show (0 : Fin 5) < 4 by decide), ite_eq_left hI,
    ite_eq_left hJ, ite_eq_left hIJ] at hirow hz hj
  change F (chordSq (X 0) (X 4)) + F (chordSq (X I) (X 4)) +
    F (chordSq (X J) (X 4)) + F (chordSq (X I) (X J)) ≤ _
  linarith only [hz, hj, hirow]

private theorem bound (p : PotentialId) (X : Config 5) {i j : Fin 3} (hij : i < j)
    (b : ℝ) (hb : 0 ≤ b) (hs : 0 ≤ slope p b) (hd : slope p b ≤ slope p (5/2))
    (hu : 79/8 ≤ t X 0 4 + t X i.succ.castSucc 4 + t X j.succ.castSucc 4 +
      t X i.succ.castSucc j.succ.castSucc)
    (hc : energy p.potential tbp < 15 * slope p b - 6 * offset p b +
      (slope p (5/2) - slope p b) * (79/8) - 4 * offset p (5/2)) :
    energy p.potential tbp < energy p.potential X := by
  let R := fun d => p.potential d - slope p b * G 1 d + offset p b
  have hn (d : ℝ) (h : d ≤ 4) : 0 ≤ R d := by
    have ht := tangent p hb (sub_nonneg.mpr h)
    simp only [sub_sub_cancel] at ht
    dsimp [R,G]
    linarith only [ht]
  have hp := four_le_energy X R hij hn
  unfold R at hp
  rw [residual_energy] at hp
  have hu' := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hd)
  have ht (a k : Fin 5) := tangent p (b := 5/2) (by norm_num)
    (sub_nonneg.mpr (chordSq_le_four (X a) (X k)))
  simp only [sub_sub_cancel] at ht
  have he : 15 ≤ energy (G 1) X := by rw [energy_G1_eq]; norm_num
  simp only [t, mul_add, sub_mul] at hu'
  simp only [G, pow_one] at hp
  linarith only [hc, hu', hp, ht 0 4, ht i.succ.castSucc 4, ht j.succ.castSucc 4,
    ht i.succ.castSucc j.succ.castSucc, mul_le_mul_of_nonneg_left he hs]

private theorem star (p : PotentialId) (X : Config 5) {i j : Fin 3} (hij : i < j)
    (hu : 79/8 ≤ t X 0 4 + t X i.succ.castSucc 4 + t X j.succ.castSucc 4 +
      t X i.succ.castSucc j.succ.castSucc) :
    energy p.potential tbp < energy p.potential X := by
  cases p
  case g5Flat =>
    apply bound _ X hij (3/2) _ _ _ hu <;> norm_num [PairTangent.slope, offset, PotentialId.tbpEnergy_eq]
  all_goals apply bound _ X hij 1 _ _ _ hu <;> norm_num [PairTangent.slope, offset, PotentialId.tbpEnergy_eq]

private noncomputable def z (v : Plane) := (inverseStereo v : E3) 2

private theorem z_mono {v w : Plane} (h : ‖v‖ ≤ ‖w‖) : z v ≤ z w := by
  unfold z
  rw [inverseStereo_coord_two, inverseStereo_coord_two]
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h 2]

private theorem north_t (q : Parameters) (i : Fin 4) :
    t (avatar q) i.castSucc 4 = 2 + 2 * z (q i) := by
  change 4 - chordSq (avatar q i.castSucc) (avatar q (Fin.last 4)) = _
  rw [avatar_castSucc, avatar_last, chordSq_inverseStereo_northPole, z, inverseStereo_coord_two]
  ring

private theorem project (c : Fin 2) (e : ℝ) (v : Plane) (h : 1 ≤ e * v c) :
    1 - z v ≤ e * (inverseStereo v : E3) c.castSucc := by
  have hcoord : (inverseStereo v : E3) c.castSucc = 2 * v c / (1 + ‖v‖ ^ 2) := by
    fin_cases c
    · exact inverseStereo_coord_zero _
    · exact inverseStereo_coord_one _
  rw [hcoord, z, inverseStereo_coord_two, sub_sub_cancel, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

private theorem pair_t (v w : Plane) (c : Fin 2) {e : ℝ} (he : e ^ 2 = 1)
    (hv : 1 ≤ e * v c) (hw : 1 ≤ e * w c) :
    (2 - (z v + z w)) ^ 2 + (z v + z w) ^ 2 ≤
      4 - chordSq (inverseStereo v) (inverseStereo w) := by
  let V : E3 := inverseStereo v
  let W : E3 := inverseStereo w
  have hz (a : Plane) : z a ≤ 1 := by
    rw [z, inverseStereo_coord_two]
    linarith [show 0 ≤ 2 / (1 + ‖a‖ ^ 2) by positivity]
  have hsum : 2 - (z v + z w) ≤ e * (V c.castSucc + W c.castSucc) := by
    dsimp [V,W]
    linarith only [project c e v hv, project c e w hw]
  have hsq := pow_le_pow_left₀ (by linarith only [hz v, hz w] : 0 ≤ 2 - (z v + z w)) hsum 2
  rw [mul_pow, he, one_mul] at hsq
  have hch : 4 - chordSq (inverseStereo v) (inverseStereo w) = ‖V + W‖ ^ 2 := by
    dsimp [V,W]
    rw [chordSq, dist_eq_norm, norm_sub_sq_real, norm_add_sq_real, SphericalGeometry.sphere_norm,
      SphericalGeometry.sphere_norm]
    ring
  rw [hch, SphericalGeometry.norm_sq_coordinates]
  simp only [PiLp.add_apply]
  change (2 - (V 2 + W 2)) ^ 2 + (V 2 + W 2) ^ 2 ≤ _
  change (2 - (V 2 + W 2)) ^ 2 ≤ _ at hsq
  fin_cases c
  · change _ ≤ (V 0 + W 0)^2 at hsq
    linarith only [hsq, sq_nonneg (V 1 + W 1)]
  · change _ ≤ (V 1 + W 1)^2 at hsq
    linarith only [hsq, sq_nonneg (V 0 + W 0)]

theorem energy_gt (p : PotentialId) (q : Parameters) (hΩ : q ∈ omegaStar)
    {i j : Fin 3} (hij : i < j) (c : Fin 2) {e : ℝ} (he : e ^ 2 = 1)
    (hi : 1 ≤ e * q i.succ c) (hj : 1 ≤ e * q j.succ c) :
    energy p.potential tbp < energy p.potential (avatar q) := by
  apply star p _ hij
  have h0 := north_t q 0
  change t (avatar q) 0 4 = _ at h0
  rw [h0, north_t, north_t]
  have hp := pair_t _ _ c he hi hj
  change _ ≤ _ + (4 - chordSq (avatar q i.succ.castSucc) (avatar q j.succ.castSucc))
  rw [avatar_castSucc, avatar_castSucc]
  nlinarith only [hp, z_mono (hΩ.2.1 i).1, z_mono (hΩ.2.1 j).1,
    sq_nonneg (z (q i.succ) + z (q j.succ) - 1/4)]

/-- Two finite rectangles in the same outer coordinate half-plane. -/
def inside (c : Fin 2) (neg : Bool) (r : Rect) : Bool :=
  if c = 0 then (if neg then decide (r.xhi ≤ -1) else decide (1 ≤ r.xlo))
  else (if neg then decide (r.yhi ≤ -1) else decide (1 ≤ r.ylo))

def check (b : Block) : Bool := decide (∃ i j : Fin 3, i < j ∧ ∃ c : Fin 2, ∃ neg : Bool,
  inside c neg (b i.succ) = true ∧ inside c neg (b j.succ) = true)

private theorem signed_coord {b : Block} {x : Configuration} (hx : Contains b x)
    (j : Fin 3) (c : Fin 2) (neg : Bool) (h : inside c neg (b j.succ) = true) :
    1 ≤ (if neg then (-1 : ℝ) else 1) * parametersOf x j.succ c := by
  have hj := hx j.succ
  fin_cases c <;> cases neg <;> simp [inside] at h ⊢
  · change (1 : ℝ) ≤ (x j.succ).1
    exact le_trans (by exact_mod_cast h) hj.1
  · change (1 : ℝ) ≤ -(x j.succ).1
    have hh := hj.2.1.trans (Rat.cast_le (K := ℝ) |>.mpr h)
    push_cast at hh
    linarith
  · change (1 : ℝ) ≤ (x j.succ).2
    exact le_trans (by exact_mod_cast h) hj.2.2.1
  · change (1 : ℝ) ≤ -(x j.succ).2
    have hh := hj.2.2.2.trans (Rat.cast_le (K := ℝ) |>.mpr h)
    push_cast at hh
    linarith

theorem sound (p : PotentialId) {b : Block} (h : check b = true) : StrictOnBlock p b := by
  obtain ⟨i,j,hij,c,neg,hi,hj⟩ := of_decide_eq_true h
  intro x hx hd
  exact energy_gt p _ (Task_G6_4.domain_subset_omegaStar p hd) hij c
    (e := if neg then -1 else 1) (by cases neg <;> norm_num)
    (signed_coord hx i c neg hi) (signed_coord hx j c neg hj)

end FivePointEnergy.Tasks.G6.CommonSide
