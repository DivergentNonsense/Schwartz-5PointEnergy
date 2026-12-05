module

public import FivePointEnergy.Tasks.G6.TightPairBounds
public import FivePointEnergy.Tasks.G6.SquareMoment
import all FivePointEnergy.Tasks.G6.SquareMoment
import all FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.PairInterval
import Mathlib.Tactic.Linarith

/-! Replay exact supporting-line witnesses using the tighter chart intervals
and either the centroid bound or the quadratic moment minimum. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.TightPairMoments

open scoped BigOperators
open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020
open PairInterval (Interval valueQ value_cast slope_cast tbpQ tbp_cast sumPairs sumPairs_eq)

inductive Moment
  | first
  | second

def exponent : Moment → ℕ
  | .first => 1
  | .second => 2

def supported : Moment → PotentialId → Bool
  | .first, _ => true
  | .second, p => SquareMoment.supported p

def lowerMoment : Moment → Block → ℚ
  | .first, b => TightPairBounds.firstMoment b
  | .second, _ => 27

def slopeQ : Moment → PotentialId → ℚ → ℚ
  | .first, p, u => PairInterval.slopeQ p u
  | .second, p, u => SquareMoment.slope p u

def residual (m : Moment) (p : PotentialId) (t s : ℚ) (d : Interval) : ℚ :=
  let r := max d.1 (min d.2 t)
  valueQ p r - s * r ^ exponent m

def checkAt (m : Moment) (p : PotentialId) (b : Block) (t : ℚ) : Bool :=
  let s := slopeQ m p t
  supported m p && decide (0 ≤ t ∧ 0 ≤ s ∧ tbpQ p <
    lowerMoment m b * s + ((TightPairBounds.intervals b).map (residual m p t s)).sum)

private theorem lowerMoment_le (m : Moment) {b : Block} {x : Configuration} (h : Contains b x) :
    (lowerMoment m b : ℝ) ≤ energy (G (exponent m)) (avatar (parametersOf x)) := by
  cases m
  · exact TightPairBounds.firstMoment_le h
  · simpa only [lowerMoment, Rat.cast_ofNat, exponent] using
      SquareMoment.second_moment (avatar (parametersOf x))

private theorem residual_le (m : Moment) (p : PotentialId) (hp : supported m p = true)
    {d : Interval} {t : ℚ} {u : ℝ} (ht : 0 ≤ t)
    (hu : 0 ≤ u) (hlo : (d.1 : ℝ) ≤ u) (hhi : u ≤ (d.2 : ℝ)) :
    (residual m p t (slopeQ m p t) d : ℝ) ≤
      p.potential (4 - u) - slopeQ m p t * u ^ exponent m := by
  cases m
  · have h := PairInterval.residual_le p (Rat.cast_nonneg.mpr ht) hu hlo hhi
    simpa only [residual, exponent, pow_one, slopeQ, value_cast, slope_cast,
      Rat.cast_sub, Rat.cast_mul, Rat.cast_max, Rat.cast_min] using h
  · have h := SquareMoment.square_residual_le p hp (Rat.cast_nonneg.mpr ht) hu hlo hhi
    simpa only [residual, exponent, slopeQ, value_cast, SquareMoment.cast_slope,
      Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_max, Rat.cast_min] using h

private theorem residual_energy (m : Moment) (X : Config 5) (F : ℝ → ℝ) (s : ℝ) :
    energy (fun d => F d - s * G (exponent m) d) X =
      energy F X - s * energy (G (exponent m)) X := by
  cases m
  · simpa only [exponent, add_zero, mul_zero] using PairTangent.residual_energy X F s 0
  · exact SquareMoment.residual_energy2 X F s

theorem soundAt (m : Moment) (p : PotentialId) {b : Block} {t : ℚ}
    (h : checkAt m p b t = true) : StrictOnBlock p b := by
  simp only [checkAt, Bool.and_eq_true] at h
  obtain ⟨hp, h⟩ := h
  obtain ⟨ht, hs, hc⟩ := of_decide_eq_true h
  intro x hx _
  let X := avatar (parametersOf x)
  let s := slopeQ m p t
  have hs' : (0 : ℝ) ≤ s := Rat.cast_nonneg.mpr hs
  have hpair (i j : Fin 5) :
      (residual m p t s (TightPairBounds.pairBounds b i j) : ℝ) ≤
        p.potential (chordSq (X i) (X j)) - s * G (exponent m) (chordSq (X i) (X j)) := by
    have hb := TightPairBounds.pairBounds_mem hx i j
    have hu := sub_nonneg.mpr (chordSq_le_four (X i) (X j))
    simpa only [s, G, sub_sub_cancel] using residual_le m p hp ht hu hb.1 hb.2
  have hsum : sumPairs (fun i j => (residual m p t s (TightPairBounds.pairBounds b i j) : ℝ)) ≤
      energy (fun d => p.potential d - s * G (exponent m) d) X := by
    rw [sumPairs_eq]
    unfold energy
    gcongr with i _ j _
    split_ifs
    · exact hpair i j
    · exact le_rfl
  rw [residual_energy] at hsum
  have hM := lowerMoment_le m hx
  have hQ := Rat.cast_lt (K := ℝ) |>.mpr hc
  change (tbpQ p : ℝ) < ((lowerMoment m b * s +
    ((TightPairBounds.intervals b).map (residual m p t s)).sum : ℚ) : ℝ) at hQ
  simp only [tbp_cast, TightPairBounds.intervals, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_add, Rat.cast_mul, add_zero] at hQ
  simp only [sumPairs] at hsum
  change energy p.potential tbp < energy p.potential X
  linarith only [hQ, hsum, mul_le_mul_of_nonneg_left hM hs']

end FivePointEnergy.Tasks.G6.TightPairMoments
