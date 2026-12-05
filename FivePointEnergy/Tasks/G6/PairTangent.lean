module

public import FivePointEnergy.TaskStatements.G6
import FivePointEnergy.Geometry.EnergyFacts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two supporting lines for the pair polynomial in u = 4 − chordSq:
one for all pairs and one for the distinguished north-pole pair. -/

open scoped BigOperators

public section

namespace FivePointEnergy.Tasks.G6.PairTangent

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

private theorem power_tangent (n : ℕ) {b u : ℝ} (hb : 0 ≤ b) (hu : 0 ≤ u) :
    0 ≤ u ^ (n + 1) - ((n : ℝ) + 1) * b ^ n * u + n * b ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := add_nonneg (mul_nonneg hu ih)
      (mul_nonneg (mul_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity) (pow_nonneg hb n))
        (sq_nonneg (u - b)))
    push_cast
    convert h using 1; ring

@[expose] noncomputable def slope : PotentialId → ℝ → ℝ
  | .g3, b => 3 * b ^ 2
  | .g4, b => 4 * b ^ 3
  | .g5Flat, b => 5 * b ^ 4 - 25
  | .g6, b => 6 * b ^ 5
  | .g10Sharp, b => 10 * b ^ 9 + 65 * b ^ 4 + 136 * b
  | .g10SharpSharp, b => 10 * b ^ 9 + 140 * b ^ 4 + 204 * b

@[expose] noncomputable def offset : PotentialId → ℝ → ℝ
  | .g3, b => 2 * b ^ 3
  | .g4, b => 3 * b ^ 4
  | .g5Flat, b => 4 * b ^ 5
  | .g6, b => 5 * b ^ 6
  | .g10Sharp, b => 9 * b ^ 10 + 52 * b ^ 5 + 68 * b ^ 2
  | .g10SharpSharp, b => 9 * b ^ 10 + 112 * b ^ 5 + 102 * b ^ 2

theorem tangent (p : PotentialId) {b u : ℝ} (hb : 0 ≤ b) (hu : 0 ≤ u) :
    slope p b * u - offset p b ≤ p.potential (4 - u) := by
  have h2 := power_tangent 1 hb hu
  have h3 := power_tangent 2 hb hu
  have h4 := power_tangent 3 hb hu
  have h5 := power_tangent 4 hb hu
  have h6 := power_tangent 5 hb hu
  have h10 := power_tangent 9 hb hu
  norm_num at h2 h3 h4 h5 h6 h10
  cases p <;> simp [slope, offset, PotentialId.potential, Contracts.Auxiliary.potential, G] <;>
    linarith only [h2, h3, h4, h5, h6, h10]

theorem residual_energy (X : Config 5) (F : ℝ → ℝ) (s k : ℝ) :
    energy (fun d => F d - s * G 1 d + k) X = energy F X - s * energy (G 1) X + 10 * k := by
  have h (i j : Fin 5) :
      (if i < j then F (chordSq (X i) (X j)) - s * G 1 (chordSq (X i) (X j)) + k else 0) =
        (if i < j then F (chordSq (X i) (X j)) else 0) -
          s * (if i < j then G 1 (chordSq (X i) (X j)) else 0) +
            (if i < j then k else 0) := by
    split_ifs <;> simp
  have hcount : (∑ i : Fin 5, ∑ j : Fin 5, if i < j then k else 0) = 10 * k := by
    change energy (fun _ => k) tbp = _
    rw [energy_tbp]
    ring
  unfold energy
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hcount]

private theorem pair_le_energy (X : Config 5) {i j : Fin 5} (hij : i < j) (F : ℝ → ℝ)
    (hF : ∀ d, d ≤ 4 → 0 ≤ F d) : F (chordSq (X i) (X j)) ≤ energy F X := by
  let f (i j : Fin 5) := if i < j then F (chordSq (X i) (X j)) else 0
  have hf (i j : Fin 5) : 0 ≤ f i j := by
    by_cases h : i < j
    · simpa [f, h] using hF _ (chordSq_le_four (X i) (X j))
    · simp [f, h]
  calc
    _ = f i j := by simp [f, hij]
    _ ≤ ∑ k : Fin 5, f i k := Finset.single_le_sum (fun k _ => hf i k) (Finset.mem_univ j)
    _ ≤ energy F X := Finset.single_le_sum
        (fun k _ => Finset.sum_nonneg fun l _ => hf k l) (Finset.mem_univ i)

private theorem north_pair {q : Parameters} {c : ℝ} (hc : 0 ≤ c) (hx : c ≤ q 0 0) :
    4 - 4 / (1 + c ^ 2) ≤ 4 - chordSq ((avatar q) 0) ((avatar q) 4) := by
  change _ ≤ 4 - chordSq (avatar q ((0 : Fin 4).castSucc)) (avatar q (Fin.last 4))
  rw [avatar_castSucc, avatar_last, chordSq_inverseStereo_northPole, plane_norm_sq]
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (add_nonneg (hc.trans hx) hc), sq_nonneg (q 0 1)]

private theorem energy_gt_pair (p : PotentialId) {X : Config 5} {i j : Fin 5}
    (hij : i < j) (b a : ℝ)
    (hb : 0 ≤ b) (ha : 0 ≤ a)
    (ha' : a ≤ 4 - chordSq (X i) (X j)) (hs : 0 ≤ slope p b) (hs' : slope p b ≤ slope p a)
    (hcal : energy p.potential tbp <
      slope p b * 15 - 9 * offset p b + (slope p a - slope p b) * a - offset p a) :
    energy p.potential tbp < energy p.potential X := by
  let d := chordSq (X i) (X j)
  have hu : 0 ≤ 4 - d := sub_nonneg.mpr (chordSq_le_four _ _)
  have hpair := pair_le_energy X hij (fun z => p.potential z - slope p b * G 1 z + offset p b) (by
    intro z hz
    have ht := tangent p hb (sub_nonneg.mpr hz)
    simp only [sub_sub_cancel] at ht
    simp only [G, pow_one]
    linarith only [ht])
  rw [residual_energy] at hpair
  change p.potential d - slope p b * (4 - d) ^ 1 + offset p b ≤ _ at hpair
  rw [pow_one] at hpair
  have hsecond := tangent p ha hu
  rw [sub_sub_cancel] at hsecond
  have hl : 15 ≤ energy (G 1) X := by rw [energy_G1_eq]; norm_num
  have hm := mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr ha')
  change 0 ≤ (slope p a - slope p b) * ((4 - d) - a) at hm
  change energy p.potential tbp < energy p.potential X
  linarith only [hpair, hsecond, hcal, hm, mul_le_mul_of_nonneg_left hl hs]

private theorem energy_gt (p : PotentialId) {q : Parameters} (b c a : ℝ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (ha : 0 ≤ a) (hx : c ≤ q 0 0)
    (ha' : a ≤ 4 - 4 / (1 + c ^ 2)) (hs : 0 ≤ slope p b) (hs' : slope p b ≤ slope p a)
    (hcal : energy p.potential tbp <
      slope p b * 15 - 9 * offset p b + (slope p a - slope p b) * a - offset p a) :
    energy p.potential tbp < energy p.potential (avatar q) :=
  energy_gt_pair p (i := 0) (j := 4) (by decide) b a hb ha (ha'.trans (north_pair hc hx))
    hs hs' hcal

/-- A chord of squared length at most 4/5 gives strict comparison for every production potential. -/
theorem energy_gt_of_short_pair (p : PotentialId) {X : Config 5} {i j : Fin 5}
    (hij : i < j) (h : chordSq (X i) (X j) ≤ 4 / 5) :
    energy p.potential tbp < energy p.potential X := by
  have hu : 16 / 5 ≤ 4 - chordSq (X i) (X j) := by linarith
  cases p <;>
    first
    | (apply energy_gt_pair _ hij (4 / 3) (16 / 5) (by norm_num) (by norm_num) hu <;>
       norm_num [slope, offset, PotentialId.tbpEnergy_eq]; done)
    | (apply energy_gt_pair _ hij (3 / 2) (16 / 5) (by norm_num) (by norm_num) hu <;>
       norm_num [slope, offset, PotentialId.tbpEnergy_eq])

/-- The north-pole pair closes the g3 tail for x₀ ≥ 19 / 10. -/
theorem energy_g3_gt_of_x (q : Parameters) (hx : 19 / 10 ≤ q 0 0) :
    energy PotentialId.g3.potential tbp < energy PotentialId.g3.potential (avatar q) := by
  apply energy_gt .g3 (4 / 3) (19 / 10) (4 - 4 / (1 + (19 / 10) ^ 2)) <;>
    first | exact hx | norm_num [slope, offset, PotentialId.tbpEnergy_eq]

/-- Any closed box whose left endpoint meets the g3 cutoff is certified. -/
theorem strictOnBlock_g3_of_x {b : Block} (hx : (19 / 10 : ℝ) ≤ ((b 0).xlo : ℝ)) :
    StrictOnBlock .g3 b :=
  fun x hbox _ => energy_g3_gt_of_x (parametersOf x) (hx.trans (hbox 0).1)

/-- The north-pole pair closes the g4 tail for x₀ ≥ 13 / 8. -/
theorem energy_g4_gt_of_x (q : Parameters) (hx : 13 / 8 ≤ q 0 0) :
    energy PotentialId.g4.potential tbp < energy PotentialId.g4.potential (avatar q) := by
  apply energy_gt .g4 (4 / 3) (13 / 8) (4 - 4 / (1 + (13 / 8) ^ 2)) <;>
    first | exact hx | norm_num [slope, offset, PotentialId.tbpEnergy_eq]

/-- Any closed box whose left endpoint meets the g4 cutoff is certified. -/
theorem strictOnBlock_g4_of_x {b : Block} (hx : (13 / 8 : ℝ) ≤ ((b 0).xlo : ℝ)) :
    StrictOnBlock .g4 b :=
  fun x hbox _ => energy_g4_gt_of_x (parametersOf x) (hx.trans (hbox 0).1)

/-- The north-pole pair closes the g5Flat tail for x₀ ≥ 3 / 2. -/
theorem energy_g5Flat_gt_of_x (q : Parameters) (hx : 3 / 2 ≤ q 0 0) :
    energy PotentialId.g5Flat.potential tbp < energy PotentialId.g5Flat.potential (avatar q) := by
  apply energy_gt .g5Flat (3 / 2) (3 / 2) (4 - 4 / (1 + (3 / 2) ^ 2)) <;>
    first | exact hx | norm_num [slope, offset, PotentialId.tbpEnergy_eq]

/-- Any closed box whose left endpoint meets the g5Flat cutoff is certified. -/
theorem strictOnBlock_g5Flat_of_x {b : Block} (hx : (3 / 2 : ℝ) ≤ ((b 0).xlo : ℝ)) :
    StrictOnBlock .g5Flat b :=
  fun x hbox _ => energy_g5Flat_gt_of_x (parametersOf x) (hx.trans (hbox 0).1)

/-- The north-pole pair closes the g6 tail for x₀ ≥ 23 / 16. -/
theorem energy_g6_gt_of_x (q : Parameters) (hx : 23 / 16 ≤ q 0 0) :
    energy PotentialId.g6.potential tbp < energy PotentialId.g6.potential (avatar q) := by
  apply energy_gt .g6 (4 / 3) (23 / 16) (4 - 4 / (1 + (23 / 16) ^ 2)) <;>
    first | exact hx | norm_num [slope, offset, PotentialId.tbpEnergy_eq]

/-- Any closed box whose left endpoint meets the g6 cutoff is certified. -/
theorem strictOnBlock_g6_of_x {b : Block} (hx : (23 / 16 : ℝ) ≤ ((b 0).xlo : ℝ)) :
    StrictOnBlock .g6 b :=
  fun x hbox _ => energy_g6_gt_of_x (parametersOf x) (hx.trans (hbox 0).1)

/-- The north-pole pair closes the g10Sharp tail for x₀ ≥ 5 / 4. -/
theorem energy_g10Sharp_gt_of_x (q : Parameters) (hx : 5 / 4 ≤ q 0 0) :
    energy PotentialId.g10Sharp.potential tbp < energy PotentialId.g10Sharp.potential (avatar q) := by
  apply energy_gt .g10Sharp (4 / 3) (5 / 4) (4 - 4 / (1 + (5 / 4) ^ 2)) <;>
    first | exact hx | norm_num [slope, offset, PotentialId.tbpEnergy_eq]

/-- Any closed box whose left endpoint meets the g10Sharp cutoff is certified. -/
theorem strictOnBlock_g10Sharp_of_x {b : Block} (hx : (5 / 4 : ℝ) ≤ ((b 0).xlo : ℝ)) :
    StrictOnBlock .g10Sharp b :=
  fun x hbox _ => energy_g10Sharp_gt_of_x (parametersOf x) (hx.trans (hbox 0).1)

/-- Restrict the first chart coordinate to x₀ ≤ c, preserving the other seven bounds. -/
def below (b : Block) (c : ℚ) : Block :=
  replace b 0 { b 0 with xhi := min (b 0).xhi c }

/-- Close the full box with the numerical comparison below the cutoff and the analytic tail. -/
theorem strictOnBlock_of_below {p : PotentialId} {b : Block} {c : ℚ}
    (tail : ∀ q : Parameters, (c : ℝ) ≤ q 0 0 →
      energy p.potential tbp < energy p.potential (avatar q))
    (lower : StrictOnBlock p (below b c)) : StrictOnBlock p b := by
  intro x hx hd
  by_cases ht : (c : ℝ) ≤ (x 0).1
  · exact tail (parametersOf x) ht
  · apply lower x _ hd
    apply in_replace hx
    have h := hx 0
    refine ⟨h.1, ?_, h.2.2⟩
    change (x 0).1 ≤ ((min (b 0).xhi c : ℚ) : ℝ)
    rw [Rat.cast_min]
    exact le_min h.2.1 (le_of_not_ge ht)

end FivePointEnergy.Tasks.G6.PairTangent
