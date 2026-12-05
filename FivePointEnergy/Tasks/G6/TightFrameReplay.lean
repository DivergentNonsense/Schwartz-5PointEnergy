module

public import FivePointEnergy.Tasks.G6.FrameMoment
public import FivePointEnergy.Tasks.G6.OmegaClip
public import FivePointEnergy.Tasks.G6.Regional
public import FivePointEnergy.Tasks.G6.RectangularExclusion
public import FivePointEnergy.Tasks.G6.TightMomentReplay
import all FivePointEnergy.Tasks.G6.FrameMoment
import all FivePointEnergy.Tasks.G6.HemisphereMoment
import all FivePointEnergy.Tasks.G6.SquareMoment
import all FivePointEnergy.Tasks.G6.PairBatches.PairReplay
import all FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.PairInterval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Frame moment certificates using tight stereographic intervals, with chart
constraints applied to each closed leaf before checking it. -/

open scoped BigOperators

@[expose] public section

namespace FivePointEnergy.Tasks.G6.TightFrameReplay

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open FivePointEnergy.Tasks.G6.PairBatches
open FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.PairInterval
  (Interval mulBounds mulBounds_mem square_mem value_cast tbpQ tbp_cast sumPairs sumPairs_eq)
open FrameMoment (Encloses sumBounds sumBounds_mem sqBounds subConst subConst_mem frame_center)

def coordinate (b : Block) (i : Fin 5) (k : Fin 3) : Interval :=
  Fin.lastCases (let n := TightPairBounds.northComponent k; (n, n))
    (fun j => TightPairBounds.stereo (b j) k) i

private theorem coordinate_mem {b : Block} {x : Configuration} (hx : Contains b x)
    (i : Fin 5) (k : Fin 3) : Encloses (coordinate b i k) (((avatar (parametersOf x)) i : E3) k) := by
  induction i using Fin.lastCases with
  | last =>
    rw [coordinate, Fin.lastCases_last, avatar_last, northPole_val]
    fin_cases k <;> norm_num [TightPairBounds.northComponent, SphericalGeometry.vec3, Encloses]
  | cast j =>
    simpa only [Encloses, coordinate, Fin.lastCases_castSucc, avatar_castSucc, parametersOf] using
      TightPairBounds.stereo_mem (hx j) k

def entry (b : Block) (k l : Fin 3) : Interval :=
  sumBounds fun i => if k = l then sqBounds (coordinate b i k)
    else mulBounds (coordinate b i k) (coordinate b i l)

private theorem entry_mem {b : Block} {x : Configuration} (hx : Contains b x) (k l : Fin 3) :
    Encloses (entry b k l) (HemisphereMoment.moment (avatar (parametersOf x)) k l) := by
  apply sumBounds_mem
  intro i
  have hk := coordinate_mem hx i k
  have hl := coordinate_mem hx i l
  split_ifs with h
  · subst l
    simpa [Encloses, sqBounds, pow_two] using square_mem hk.1 hk.2
  · exact mulBounds_mem hk hl

def frameSq (b : Block) : ℚ :=
  ∑ k, ∑ l, (sqBounds (subConst (entry b k l) (if k = l then 5/3 else 0))).1

/-- Combine the tightened centroid and frame bounds with the global quadratic minimum. -/
def lower (b : Block) : ℚ :=
  max 27 (80/3 + 4 * (TightPairBounds.firstMoment b - 15) + 2 * frameSq b)

theorem lower_sound {b : Block} {x : Configuration} (hx : Contains b x) :
    (lower b : ℝ) ≤ energy (G 2) (avatar (parametersOf x)) := by
  let X := avatar (parametersOf x)
  change _ ≤ energy (G 2) X
  have hfirst := TightPairBounds.firstMoment_le hx
  change (TightPairBounds.firstMoment b : ℝ) ≤ energy (G 1) X at hfirst
  have hframe : (frameSq b : ℝ) ≤ ∑ k : Fin 3, ∑ l : Fin 3,
      (HemisphereMoment.moment X k l - if k = l then 5/3 else 0)^2 := by
    simp only [frameSq, Rat.cast_sum]
    apply Finset.sum_le_sum
    intro k _
    apply Finset.sum_le_sum
    intro l _
    have hi := subConst_mem (t := if k = l then 5/3 else 0) (entry_mem hx k l)
    by_cases hkl : k = l <;> simpa [hkl, sqBounds, X] using (square_mem hi.1 hi.2).1
  rw [frame_center] at hframe
  simp only [lower, Rat.cast_max, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_sub,
    Rat.cast_ofNat]
  refine max_le (SquareMoment.second_moment X) ?_
  rw [HemisphereMoment.second_energy]
  linarith only [hfirst, hframe]

def checkAt (p : PotentialId) (b : Block) (t : ℚ) : Bool :=
  let s := SquareMoment.slope p t
  SquareMoment.supported p && decide (0 ≤ t ∧ tbpQ p < lower b * s +
      ((TightPairBounds.intervals b).map (SquareMoment.residual p t s)).sum)

theorem soundAt (p : PotentialId) {b : Block} {t : ℚ}
    (h : checkAt p b t = true) : StrictOnBlock p b := by
  simp only [checkAt, Bool.and_eq_true] at h
  obtain ⟨hp, h⟩ := h
  obtain ⟨ht, hc⟩ := of_decide_eq_true h
  intro x hx _
  let X := avatar (parametersOf x)
  let s := SquareMoment.slope p t
  have hs : (0 : ℝ) ≤ s := by
    rw [show (s : ℝ) = SquareMoment.slope p (t : ℝ) from SquareMoment.cast_slope p t]
    exact SquareMoment.slope_nonneg p (Rat.cast_nonneg.mpr ht)
  have hpair (i j : Fin 5) :
      (SquareMoment.residual p t s (TightPairBounds.pairBounds b i j) : ℝ) ≤
        p.potential (chordSq (X i) (X j)) - s * G 2 (chordSq (X i) (X j)) := by
    have hb := TightPairBounds.pairBounds_mem hx i j
    have hu := sub_nonneg.mpr (chordSq_le_four (X i) (X j))
    have hr := SquareMoment.square_residual_le p hp (Rat.cast_nonneg.mpr ht) hu hb.1 hb.2
    simpa only [SquareMoment.residual, value_cast, Rat.cast_sub, Rat.cast_mul, Rat.cast_max,
      Rat.cast_min, Rat.cast_pow, s, SquareMoment.cast_slope, G, sub_sub_cancel] using hr
  have hsum : sumPairs (fun i j => (SquareMoment.residual p t s (TightPairBounds.pairBounds b i j) : ℝ))
      ≤ energy (fun d => p.potential d - s * G 2 d) X := by
    rw [sumPairs_eq]
    unfold energy
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      split_ifs
      · exact hpair i j
      · exact le_rfl
  rw [SquareMoment.residual_energy2] at hsum
  have hQ := Rat.cast_lt (K := ℝ) |>.mpr hc
  change (tbpQ p : ℝ) < ((lower b * s +
      ((TightPairBounds.intervals b).map (SquareMoment.residual p t s)).sum : ℚ) : ℝ) at hQ
  simp only [tbp_cast, TightPairBounds.intervals, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Rat.cast_add, Rat.cast_mul, add_zero] at hQ
  simp only [sumPairs] at hsum
  change energy p.potential tbp < energy p.potential X
  linarith only [hQ, hsum, mul_le_mul_of_nonneg_right (lower_sound hx) hs]

def empty (b : Block) : Bool :=
  decide (∃ i : Fin 4, (b i).xhi < (b i).xlo ∨ (b i).yhi < (b i).ylo)

private theorem empty_sound {p : PotentialId} {b : Block} (h : empty b = true) :
    StrictOnBlock p b := by
  obtain ⟨i, hi⟩ := of_decide_eq_true h
  intro x hx _
  obtain ⟨hx₀, hx₁, hy₀, hy₁⟩ := hx i
  rcases hi with hi | hi
  · exact False.elim ((Rat.cast_lt.mpr hi).not_ge (hx₀.trans hx₁))
  · exact False.elim ((Rat.cast_lt.mpr hi).not_ge (hy₀.trans hy₁))

def acceptLeaf (p : PotentialId) (t₉ t₁₁ : ℚ) (k : ℕ) (b : Block) : Bool :=
  let c := OmegaClip.clip b
  if k = 9 then checkAt p c t₉
  else if k = 11 then checkAt p c t₁₁
  else if k = 10 then empty c || Regional.check p c
  else if k = 4 then PairReplay.acceptLeaf [p] k c
  else RectangularExclusion.check k c

private theorem acceptLeaf_sound {p : PotentialId} {t₉ t₁₁ : ℚ} {k : ℕ} {b : Block}
    (h : acceptLeaf p t₉ t₁₁ k b = true) : StrictOnBlock p b := by
  apply OmegaClip.strictOnBlock
  unfold acceptLeaf at h
  split at h
  · exact soundAt p h
  split at h
  · exact soundAt p h
  split at h
  · simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · exact empty_sound h
    · exact Regional.sound p h
  split at h
  · exact PairReplay.acceptLeaf_sound h p (by simp)
  · exact RectangularExclusion.sound h

theorem replay_sound (p : PotentialId) (t₉ t₁₁ : ℚ) (b : Block) (n : ℕ) (words : List ℕ)
    (h : checkPackedWith (acceptLeaf p t₉ t₁₁) b n words = true) : StrictOnBlock p b :=
  Task_G6_4.replayPacked_sound (fun _ _ hk => acceptLeaf_sound hk)
    n [b] { rest := words } h b (List.mem_singleton_self b)

end FivePointEnergy.Tasks.G6.TightFrameReplay
