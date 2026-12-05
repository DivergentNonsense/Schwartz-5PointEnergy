module

public import FivePointEnergy.Tasks.G6.FrameMoment
public import FivePointEnergy.Tasks.G6.PairBatches.BelowReplay
import all FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.PairInterval
import all FivePointEnergy.Tasks.G6.PairBatches.BelowReplay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A second-moment bound for the signed quintic potential. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.FlatFrameMoment

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.PairInterval
open FivePointEnergy.Tasks.G6.PairBatches

def slope {K : Type*} [Field K] (t : K) : K := 5 / 2 * t ^ 3 - 25 / (2 * t)

private theorem cast_slope (t : ℚ) : ((slope t : ℚ) : ℝ) = slope (t : ℝ) := by
  simp [slope]

private theorem slope_mono {t r : ℝ} (ht : 0 < t) (htr : t ≤ r) : slope t ≤ slope r := by
  have hfrac : (25 : ℝ) / (2 * r) ≤ 25 / (2 * t) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left htr (by positivity))
  have hpow := pow_le_pow_left₀ ht.le htr 3
  unfold slope
  linarith only [hfrac, hpow]

private theorem slope_nonneg {t : ℝ} (ht : 3 / 2 ≤ t) : 0 ≤ slope t := by
  have h : 0 ≤ slope (3 / 2 : ℝ) := by norm_num [slope]
  exact h.trans (slope_mono (by norm_num) ht)

/-- The flat quintic as a function of the squared pair base has a supporting line. -/
private theorem support_quad {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) :
    PotentialId.g5Flat.potential (4 - t) + slope t * (u^2 - t^2) ≤
      PotentialId.g5Flat.potential (4 - u) := by
  have e : (u^5 - 25*u) - (t^5 - 25*t) - slope t * (u^2 - t^2) =
      (u - t)^2 * (u^3 + 2*t*u^2 + 3*t^2*u + 3/2*t^3 + 25/(2*t)) := by
    unfold slope
    field_simp [ht.ne']
    ring
  have hn : 0 ≤ (u - t)^2 * (u^3 + 2*t*u^2 + 3*t^2*u + 3/2*t^3 + 25/(2*t)) := by
    positivity
  simp only [PotentialId.potential, Contracts.Auxiliary.potential, G, pow_one, sub_sub_cancel]
  linarith only [e, hn]

private theorem residual_le {t lo hi u : ℝ} (ht : 0 < t) (hu : 0 ≤ u)
    (hl : lo ≤ u) (hh : u ≤ hi) :
    let r := max lo (min hi t)
    PotentialId.g5Flat.potential (4-r) - slope t * r^2 ≤
      PotentialId.g5Flat.potential (4-u) - slope t * u^2 := by
  let r := max lo (min hi t)
  change PotentialId.g5Flat.potential (4-r) - slope t * r^2 ≤ _
  have hr : 0 ≤ r := (le_min (hu.trans hh) ht.le).trans (le_max_right _ _)
  rcases eq_or_lt_of_le hr with hr0 | hrp
  · have hmin : min hi t ≤ 0 := (le_max_right lo _).trans hr0.symm.le
    have hhi : hi ≤ 0 := (min_le_iff.mp hmin).resolve_right ht.not_ge
    rw [← hr0, le_antisymm (hh.trans hhi) hu]
  · have hm : 0 ≤ (slope r - slope t) * (u^2-r^2) := by
      rcases lt_or_ge t lo with hlo | hlo
      · have e : r = lo := max_eq_left ((min_le_right _ _).trans hlo.le)
        rw [e]
        exact mul_nonneg (sub_nonneg.mpr (slope_mono ht hlo.le))
          (sub_nonneg.mpr (pow_le_pow_left₀ (ht.le.trans hlo.le) hl 2))
      · rcases lt_or_ge hi t with hhi | hhi
        · have e : r = hi := by simp [r, min_eq_left hhi.le, max_eq_right (hl.trans hh)]
          have hp : 0 < hi := e ▸ hrp
          rw [e]
          exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (slope_mono hp hhi.le))
            (sub_nonpos.mpr (pow_le_pow_left₀ hu hh 2))
        · have e : r = t := by simp [r, min_eq_right hhi, max_eq_right hlo]
          rw [e, sub_self, zero_mul]
    linarith only [hm, support_quad hrp hu]

def tangents : List ℚ := [3/2, 25/16, 13/8, 27/16, 7/4, 15/8, 2, 9/4]

def checkAt (m : ℚ) (ds : List Interval) (t : ℚ) : Bool :=
  let s := slope t
  decide (3/2 ≤ t ∧ tbpQ .g5Flat < m*s + (ds.map (SquareMoment.residual .g5Flat t s)).sum)

private theorem soundAt {b : Block} {m t : ℚ}
    (hm : ∀ {x : Configuration}, Contains b x →
      (m : ℝ) ≤ energy (G 2) (avatar (parametersOf x)))
    (h : checkAt m (intervals b) t = true) : StrictOnBlock .g5Flat b := by
  unfold checkAt at h
  obtain ⟨ht, hc⟩ := of_decide_eq_true h
  intro x hx _
  let X := avatar (parametersOf x)
  let s := slope t
  have ht' : (3 / 2 : ℝ) ≤ (t : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr ht
  have hs : (0 : ℝ) ≤ (s : ℝ) := by
    simpa only [s, cast_slope] using slope_nonneg ht'
  have hpair (i j : Fin 5) :
      (SquareMoment.residual .g5Flat t s (pairBounds b i j) : ℝ) ≤
        PotentialId.g5Flat.potential (chordSq (X i) (X j)) - s * G 2 (chordSq (X i) (X j)) := by
    have hb := pairBounds_mem hx i j
    have hu := sub_nonneg.mpr (chordSq_le_four (X i) (X j))
    have hp := residual_le (by linarith only [ht']) hu hb.1 hb.2
    simpa only [SquareMoment.residual, value_cast, Rat.cast_sub, Rat.cast_mul, Rat.cast_max, Rat.cast_min,
      Rat.cast_pow, s, cast_slope, G, sub_sub_cancel] using hp
  have hsum : sumPairs (fun i j => (SquareMoment.residual .g5Flat t s (pairBounds b i j) : ℝ)) ≤
      energy (fun d => PotentialId.g5Flat.potential d - s * G 2 d) X := by
    rw [sumPairs_eq]
    unfold energy
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      split_ifs
      · exact hpair i j
      · exact le_rfl
  rw [SquareMoment.residual_energy2] at hsum
  have hQ := Rat.cast_lt (K := ℝ) |>.mpr hc
  change (tbpQ .g5Flat : ℝ) <
    ((m * s + ((intervals b).map (SquareMoment.residual .g5Flat t s)).sum : ℚ) : ℝ) at hQ
  simp only [tbp_cast, intervals, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Rat.cast_add, Rat.cast_mul, add_zero] at hQ
  simp only [sumPairs] at hsum
  change energy PotentialId.g5Flat.potential tbp < energy PotentialId.g5Flat.potential X
  linarith only [hQ, hsum, mul_le_mul_of_nonneg_right (hm hx) hs]

def globalCheck (b : Block) : Bool :=
  let ds := intervals b
  tangents.any (checkAt 27 ds)

theorem globalSound {b : Block} (h : globalCheck b = true) : StrictOnBlock .g5Flat b := by
  obtain ⟨t, _, ht⟩ := List.any_eq_true.mp h
  exact soundAt (fun {x} _ => by exact_mod_cast SquareMoment.second_moment (avatar (parametersOf x))) ht

def frameCheck (b : Block) : Bool :=
  let ds := intervals b
  let m := FrameMoment.secondLower b
  tangents.any (checkAt m ds)

theorem frameSound {b : Block} (h : frameCheck b = true) : StrictOnBlock .g5Flat b := by
  obtain ⟨t, _, ht⟩ := List.any_eq_true.mp h
  exact soundAt FrameMoment.secondLower_sound ht

/-- Opcode 11 uses the global second moment. Opcode 4 also accepts the frame bound. -/
def acceptLeaf (k : ℕ) (b : Block) : Bool :=
  if k = 11 then globalCheck b
  else BelowReplay.acceptLeaf .g5Flat k b || (k == 4 && frameCheck b)

private theorem acceptLeaf_sound (k : ℕ) (b : Block) (h : acceptLeaf k b = true) :
    StrictOnBlock .g5Flat b := by
  unfold acceptLeaf at h
  split at h
  · exact globalSound h
  · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨_, h⟩
    · exact BelowReplay.acceptLeaf_sound k b h
    · exact frameSound h

theorem replay_sound (b : Block) (n : ℕ) (words : List ℕ)
    (h : checkPackedWith acceptLeaf b n words = true) : StrictOnBlock .g5Flat b :=
  Task_G6_4.replayPacked_sound acceptLeaf_sound n [b] { rest := words }
    h b (List.mem_singleton_self b)

end FivePointEnergy.Tasks.G6.FlatFrameMoment
