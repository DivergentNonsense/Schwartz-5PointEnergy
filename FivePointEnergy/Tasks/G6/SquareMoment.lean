module

public import FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.PairInterval
import all FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.PairInterval
import FivePointEnergy.Tasks.G1.Task_G1_10

/-! A checked second-moment bound on the five-point energy. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.SquareMoment

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.PairInterval

def supported : PotentialId → Bool
  | .g5Flat => false
  | _ => true

def slope {K : Type*} [Field K] (p : PotentialId) (t : K) : K :=
  match p with
  | .g3 => 3 / 2 * t
  | .g4 => 2 * t ^ 2
  | .g5Flat => 0
  | .g6 => 3 * t ^ 4
  | .g10Sharp => 5 * t ^ 8 + 65 / 2 * t ^ 3 + 68
  | .g10SharpSharp => 5 * t ^ 8 + 70 * t ^ 3 + 102

private theorem cast_slope (p : PotentialId) (t : ℚ) :
    ((slope p t : ℚ) : ℝ) = slope p (t : ℝ) := by
  cases p <;> simp [slope]

theorem slope_nonneg (p : PotentialId) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ slope p t := by
  cases p <;> simp only [slope] <;> positivity

theorem slope_mono (p : PotentialId) {t r : ℝ} (ht : 0 ≤ t) (htr : t ≤ r) :
    slope p t ≤ slope p r := by
  cases p <;> simp only [slope] <;> gcongr

theorem support_quad (p : PotentialId) (hp : supported p = true)
    {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    p.potential (4 - t) + slope p t * (u^2 - t^2) ≤ p.potential (4 - u) := by
  have h3 : u^3 - t^3 - (3/2*t)*(u^2-t^2) = (u-t)^2*(u+t/2) := by ring
  have h4 : u^4 - t^4 - (2*t^2)*(u^2-t^2) = (u^2-t^2)^2 := by ring
  have h5 : u^5 - t^5 - (5/2*t^3)*(u^2-t^2) =
      (u-t)^2*(u^3 + 2*t*u^2 + 3*t^2*u + 3/2*t^3) := by ring
  have h6 : u^6 - t^6 - (3*t^4)*(u^2-t^2) = (u^2-t^2)^2*(u^2+2*t^2) := by ring
  have h10 : u^10 - t^10 - (5*t^8)*(u^2-t^2) =
      (u^2-t^2)^2*(u^6+2*u^4*t^2+3*u^2*t^4+4*t^6) := by ring
  have e3 : 0 ≤ u^3 - t^3 - (3/2*t)*(u^2-t^2) := by rw [h3]; positivity
  have e4 : 0 ≤ u^4 - t^4 - (2*t^2)*(u^2-t^2) := by rw [h4]; positivity
  have e5 : 0 ≤ u^5 - t^5 - (5/2*t^3)*(u^2-t^2) := by rw [h5]; positivity
  have e6 : 0 ≤ u^6 - t^6 - (3*t^4)*(u^2-t^2) := by rw [h6]; positivity
  have e10 : 0 ≤ u^10 - t^10 - (5*t^8)*(u^2-t^2) := by rw [h10]; positivity
  cases p <;> simp [supported] at hp
  all_goals simp [slope, PotentialId.potential, Contracts.Auxiliary.potential, G]
  all_goals nlinarith only [e3, e4, e5, e6, e10]

private theorem square_residual_le (p : PotentialId) (hp : supported p = true)
    {t lo hi u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hl : lo ≤ u) (hh : u ≤ hi) :
    let r := max lo (min hi t)
    p.potential (4-r) - slope p t * r^2 ≤ p.potential (4-u) - slope p t * u^2 := by
  let r := max lo (min hi t)
  have hr : 0 ≤ r := (le_min (hu.trans hh) ht).trans (le_max_right _ _)
  have hm : 0 ≤ (slope p r - slope p t) * (u^2-r^2) := by
    rcases lt_or_ge t lo with h | h
    · have e : r = lo := max_eq_left ((min_le_right _ _).trans h.le)
      rw [e]
      exact mul_nonneg (sub_nonneg.mpr (slope_mono p ht h.le))
        (sub_nonneg.mpr (pow_le_pow_left₀ (ht.trans h.le) hl 2))
    · rcases lt_or_ge hi t with a | a
      · have e : r = hi := by simp [r,min_eq_left a.le,max_eq_right (hl.trans hh)]
        rw [e]
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (slope_mono p (hu.trans hh) a.le))
          (sub_nonpos.mpr (pow_le_pow_left₀ hu hh 2))
      · have e : r = t := by simp [r,min_eq_right a,max_eq_right h]
        rw [e, sub_self, zero_mul]
  change p.potential (4-r) - _ ≤ _
  nlinarith only [hm, support_quad p hp hr hu]

def residual (p : PotentialId) (t s : ℚ) (d : Interval) : ℚ :=
  let r := max d.1 (min d.2 t)
  valueQ p r - s * r^2

def testAt (p : PotentialId) (ds : List Interval) (t : ℚ) : Bool :=
  let s := slope p t
  supported p && decide (0 ≤ t ∧ tbpQ p < 27*s + (ds.map (residual p t s)).sum)

theorem residual_energy2 (X : Config 5) (F : ℝ → ℝ) (s : ℝ) :
    energy (fun d => F d - s * G 2 d) X = energy F X - s * energy (G 2) X := by
  have h (i j : Fin 5) :
      (if i < j then F (chordSq (X i) (X j)) - s * G 2 (chordSq (X i) (X j)) else 0) =
        (if i < j then F (chordSq (X i) (X j)) else 0) -
          s * (if i < j then G 2 (chordSq (X i) (X j)) else 0) := by
    split_ifs <;> simp
  unfold energy
  simp_rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Tumanov's minimum in the chord-base normalization. -/
theorem second_moment (X : Config 5) : 27 ≤ energy (G 2) X := by
  have h := (FivePointEnergy.Tasks.G1.Task_G1_10.proof X).1
  rw [energy_tbp] at h
  norm_num [G] at h
  exact h

theorem soundAt (p : PotentialId) {b : Block} {t : ℚ}
    (h : testAt p (intervals b) t = true) : StrictOnBlock p b := by
  change (supported p && _) = true at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hp, h⟩ := h
  obtain ⟨ht, hc⟩ := of_decide_eq_true h
  intro x hx _
  let X := avatar (parametersOf x)
  let s := slope p t
  have h₀ : (0 : ℝ) ≤ (s : ℝ) := by
    rw [show (s : ℝ) = slope p (t : ℝ) from cast_slope p t]
    exact slope_nonneg p (Rat.cast_nonneg.mpr ht)
  have hpair (i j : Fin 5) :
      (residual p t s (pairBounds b i j) : ℝ) ≤
        p.potential (chordSq (X i) (X j)) - s * G 2 (chordSq (X i) (X j)) := by
    have hb := pairBounds_mem hx i j
    have hu := sub_nonneg.mpr (chordSq_le_four (X i) (X j))
    have h' := square_residual_le p hp (Rat.cast_nonneg.mpr ht) hu hb.1 hb.2
    simpa only [residual, value_cast, Rat.cast_sub, Rat.cast_mul, Rat.cast_max, Rat.cast_min,
      Rat.cast_pow, s, cast_slope, G, sub_sub_cancel] using h'
  have hsum : sumPairs (fun i j => (residual p t s (pairBounds b i j) : ℝ)) ≤
      energy (fun d => p.potential d - s * G 2 d) X := by
    rw [sumPairs_eq]
    unfold energy
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    split_ifs
    · exact hpair i j
    · exact le_rfl
  rw [residual_energy2] at hsum
  have hG2 := second_moment X
  have hQ := Rat.cast_lt (K := ℝ) |>.mpr hc
  change (tbpQ p : ℝ) < ((27 * s + ((intervals b).map (residual p t s)).sum : ℚ) : ℝ) at hQ
  simp only [tbp_cast, intervals, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, add_zero] at hQ
  simp only [sumPairs] at hsum
  change energy p.potential tbp < energy p.potential X
  linarith only [hQ, hsum, mul_le_mul_of_nonneg_left hG2 h₀]

end FivePointEnergy.Tasks.G6.SquareMoment
