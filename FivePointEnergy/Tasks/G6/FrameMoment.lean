module

public import FivePointEnergy.Tasks.G6.SquareMoment
import all FivePointEnergy.Tasks.G6.SquareMoment
import all FivePointEnergy.Tasks.G6.HemisphereMoment
import all FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.PairInterval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Box-dependent first and second moments from the centroid and the frame matrix. -/

open scoped BigOperators InnerProductSpace

@[expose] public section

namespace FivePointEnergy.Tasks.G6.FrameMoment

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.PairInterval

def coordinate (b : Block) (i : Fin 5) (k : Fin 3) : Interval :=
  Fin.lastCases (if k = 2 then (1, 1) else (0, 0)) (fun j =>
    let s := stereoBounds (b j)
    if k = 0 then s.1 else if k = 1 then s.2.1 else s.2.2) i

private abbrev Encloses (a : Interval) (x : ℝ) := (a.1 : ℝ) ≤ x ∧ x ≤ (a.2 : ℝ)

private theorem coordinate_mem {b : Block} {x : Configuration} (hx : Contains b x)
    (i : Fin 5) (k : Fin 3) : Encloses (coordinate b i k) (((avatar (parametersOf x)) i : E3) k) := by
  induction i using Fin.lastCases with
  | last =>
    rw [coordinate, Fin.lastCases_last, avatar_last, northPole_val]
    fin_cases k <;> norm_num [SphericalGeometry.vec3, Encloses]
  | cast j =>
    rw [coordinate, Fin.lastCases_castSucc, avatar_castSucc]
    obtain ⟨ha, hb, hc⟩ := stereoBounds_mem (hx j)
    fin_cases k
    · exact ha
    · exact hb
    · exact hc

def sumBounds (f : Fin 5 → Interval) : Interval := ((∑ i, (f i).1), ∑ i, (f i).2)

private theorem sumBounds_mem {f : Fin 5 → Interval} {u : Fin 5 → ℝ}
    (h : ∀ i, Encloses (f i) (u i)) : Encloses (sumBounds f) (∑ i, u i) := by
  simp only [Encloses, sumBounds, Rat.cast_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (h i).1, Finset.sum_le_sum fun i _ => (h i).2⟩

def sqBounds (a : Interval) : Interval := square a.1 a.2
def subConst (a : Interval) (t : ℚ) : Interval := (a.1 - t, a.2 - t)

private theorem subConst_mem {a : Interval} {t : ℚ} {u : ℝ} (h : Encloses a u) :
    Encloses (subConst a t) (u - t) := by
  simp only [Encloses, subConst, Rat.cast_sub]
  exact ⟨sub_le_sub_right h.1 _, sub_le_sub_right h.2 _⟩

def centroidSq (b : Block) : ℚ :=
  ∑ k, (sqBounds (sumBounds fun i => coordinate b i k)).1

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
    simpa only [sqBounds, pow_two] using square_mem hk.1 hk.2
  · exact mulBounds_mem hk hl

def frameSq (b : Block) : ℚ :=
  ∑ k, ∑ l, (sqBounds (subConst (entry b k l) (if k = l then 5/3 else 0))).1

/-- A squared centroid interval gives a lower bound on the first chord-base moment. -/
def firstLower (b : Block) : ℚ := 15 + centroidSq b

/-- The maximum of Tumanov's global bound and the certificate's box-dependent bound. -/
def secondLower (b : Block) : ℚ := max 27 (80/3 + 4 * centroidSq b + 2 * frameSq b)

theorem firstLower_sound {b : Block} {x : Configuration} (hx : Contains b x) :
    (firstLower b : ℝ) ≤ energy (G 1) (avatar (parametersOf x)) := by
  let X := avatar (parametersOf x)
  change _ ≤ energy (G 1) X
  have h := Finset.sum_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin 3))) =>
    let hi := sumBounds_mem (fun i => coordinate_mem hx i k)
    (square_mem hi.1 hi.2).1)
  have hnorm : (∑ k : Fin 3, (∑ i : Fin 5, (X i : E3) k)^2) = ‖∑ i, (X i : E3)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [pow_two]
  simp only [firstLower, centroidSq, Rat.cast_add, Rat.cast_ofNat, Rat.cast_sum, energy_G1_eq]
  norm_num
  rw [← hnorm]
  exact h

private theorem frame_center (X : Config 5) :
    (∑ k : Fin 3, ∑ l : Fin 3,
      (HemisphereMoment.moment X k l - if k = l then 5/3 else 0)^2) =
      (∑ k : Fin 3, ∑ l : Fin 3, HemisphereMoment.moment X k l ^ 2) - 25/3 := by
  have ht := HemisphereMoment.trace_eq X
  simp only [Fin.sum_univ_three] at ht ⊢
  norm_num [Fin.isValue] at ⊢
  nlinarith only [ht]

theorem secondLower_sound {b : Block} {x : Configuration} (hx : Contains b x) :
    (secondLower b : ℝ) ≤ energy (G 2) (avatar (parametersOf x)) := by
  let X := avatar (parametersOf x)
  have hfirst := firstLower_sound hx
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
  simp only [secondLower, Rat.cast_max, Rat.cast_add, Rat.cast_mul, Rat.cast_div,
    Rat.cast_ofNat]
  refine max_le (SquareMoment.second_moment X) ?_
  rw [HemisphereMoment.second_energy]
  simp only [firstLower, Rat.cast_add, Rat.cast_ofNat] at hfirst
  linarith only [hfirst, hframe]

open SquareMoment

def squareTestAt (p : PotentialId) (b : Block) (t : ℚ) : Bool :=
  let s := SquareMoment.slope p t
  supported p && decide (0 ≤ t ∧ tbpQ p < secondLower b * s +
    ((intervals b).map (residual p t s)).sum)

theorem squareTestAt_sound (p : PotentialId) {b : Block} {t : ℚ}
    (h : squareTestAt p b t = true) : StrictOnBlock p b := by
  simp only [squareTestAt, Bool.and_eq_true] at h
  obtain ⟨hp, hc⟩ := h
  obtain ⟨ht, hc⟩ := of_decide_eq_true hc
  intro x hx _
  let X := avatar (parametersOf x)
  let s := SquareMoment.slope p t
  have hs : (0 : ℝ) ≤ (s : ℝ) := by
    rw [show (s : ℝ) = SquareMoment.slope p (t : ℝ) from cast_slope p t]
    exact slope_nonneg p (Rat.cast_nonneg.mpr ht)
  have hpair (i j : Fin 5) :
      (residual p t s (pairBounds b i j) : ℝ) ≤
        p.potential (chordSq (X i) (X j)) - s * G 2 (chordSq (X i) (X j)) := by
    have hb := pairBounds_mem hx i j
    have hu := sub_nonneg.mpr (chordSq_le_four (X i) (X j))
    have hr := square_residual_le p hp (Rat.cast_nonneg.mpr ht) hu hb.1 hb.2
    simpa only [SquareMoment.residual, FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.PairInterval.value_cast, Rat.cast_sub, Rat.cast_mul, Rat.cast_max, Rat.cast_min,
      Rat.cast_pow, s, cast_slope, G, sub_sub_cancel] using hr
  have hsum : sumPairs (fun i j => (residual p t s (pairBounds b i j) : ℝ)) ≤
      energy (fun d => p.potential d - s * G 2 d) X := by
    rw [sumPairs_eq]
    unfold energy
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      split_ifs
      · exact hpair i j
      · exact le_rfl
  rw [residual_energy2] at hsum
  have hQ := Rat.cast_lt (K := ℝ) |>.mpr hc
  change (tbpQ p : ℝ) < ((secondLower b * s + ((intervals b).map (residual p t s)).sum : ℚ) : ℝ) at hQ
  simp only [tbp_cast, intervals, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Rat.cast_add, Rat.cast_mul, add_zero] at hQ
  simp only [sumPairs] at hsum
  change energy p.potential tbp < energy p.potential X
  linarith only [hQ, hsum, mul_le_mul_of_nonneg_right (secondLower_sound hx) hs]

end FivePointEnergy.Tasks.G6.FrameMoment
