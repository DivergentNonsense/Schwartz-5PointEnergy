module

public import FivePointEnergy.Tasks.G6.TightFrameReplay
public import FivePointEnergy.Tasks.G6.FlatFrameMoment
import all FivePointEnergy.Tasks.G6.FlatFrameMoment
import all FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.PairInterval
import Mathlib.Tactic.Linarith

@[expose] public section

namespace FivePointEnergy.Tasks.G6.TightFlatFrame

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open Batches.g4_root0_0022020.PairInterval (Interval tbpQ tbp_cast value_cast sumPairs sumPairs_eq)

def check (b : Block) (t : ℚ) : Bool :=
  let m := TightFrameReplay.lower b
  let ds := TightPairBounds.intervals b
  let s := FlatFrameMoment.slope t
  decide (3/2 ≤ t ∧ tbpQ .g5Flat < m*s + (ds.map (SquareMoment.residual .g5Flat t s)).sum)

theorem sound {b : Block} {t : ℚ} (h : check b t = true) : StrictOnBlock .g5Flat b := by
  unfold check at h
  obtain ⟨ht, hc⟩ := of_decide_eq_true h
  intro x hx _
  let X := avatar (parametersOf x)
  let s := FlatFrameMoment.slope t
  have ht' : (3 / 2 : ℝ) ≤ (t : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr ht
  have hs : (0 : ℝ) ≤ (s : ℝ) := by
    simpa only [s, FlatFrameMoment.cast_slope] using FlatFrameMoment.slope_nonneg ht'
  have hpair (i j : Fin 5) :
      (SquareMoment.residual .g5Flat t s (TightPairBounds.pairBounds b i j) : ℝ) ≤
        PotentialId.g5Flat.potential (chordSq (X i) (X j)) - s * G 2 (chordSq (X i) (X j)) := by
    have hb := TightPairBounds.pairBounds_mem hx i j
    have hu := sub_nonneg.mpr (chordSq_le_four (X i) (X j))
    have hp := FlatFrameMoment.residual_le (by linarith only [ht']) hu hb.1 hb.2
    simpa only [SquareMoment.residual, value_cast, Rat.cast_sub, Rat.cast_mul, Rat.cast_max, Rat.cast_min,
      Rat.cast_pow, s, FlatFrameMoment.cast_slope, G, sub_sub_cancel] using hp
  have hsum : sumPairs (fun i j => (SquareMoment.residual .g5Flat t s (TightPairBounds.pairBounds b i j) : ℝ)) ≤
      energy (fun d => PotentialId.g5Flat.potential d - s * G 2 d) X := by
    rw [sumPairs_eq]
    unfold energy
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      split_ifs
      · exact hpair i j
      · exact le_rfl
  rw [SquareMoment.residual_energy2] at hsum
  have hQ := Rat.cast_lt (K := ℝ) |>.mpr hc
  simp only [tbp_cast, TightPairBounds.intervals, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Rat.cast_add, Rat.cast_mul, add_zero] at hQ
  simp only [sumPairs] at hsum
  change energy PotentialId.g5Flat.potential tbp < energy PotentialId.g5Flat.potential X
  linarith only [hQ, hsum, mul_le_mul_of_nonneg_right (TightFrameReplay.lower_sound hx) hs]

end FivePointEnergy.Tasks.G6.TightFlatFrame
