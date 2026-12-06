module

public import FivePointEnergy.Tasks.G6.GroupedOppositeBound
import all FivePointEnergy.Tasks.G6.GroupedOppositeBound
import all FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.PairInterval
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Regroup the flat-quintic tangents at the three triangular-bipyramid pair bases. -/

@[expose] public section
namespace FivePointEnergy.Tasks.G6.FlatBipyramidBound

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open Batches.g4_root0_0022020.PairInterval (Interval chord_base_eq_dot residualQ slopeQ tbpQ tbp_cast sumPairs sumPairs_eq)
open GroupedOppositeBound (opposite opposite_mem pair_bound)

def contact (i j : Fin 5) : ℚ :=
  if i = 0 ∧ j = 2 then 0 else if (i = 1 ∨ i = 3) ∧ (j = 3 ∨ j = 4) then 1 else 2

def quad {K : Type*} [CommRing K] (x y : K) : K := -25*x^2 - 20*y^2 + 110*x*y

def corners (p q : Interval) : ℚ :=
  min (min (quad p.1 q.1) (quad p.1 q.2)) (min (quad p.2 q.1) (quad p.2 q.2))

def ringBox (b : Block) (k : Fin 3) : Interval :=
  let q := opposite b 1 3 k
  let n := TightPairBounds.northComponent k
  (q.1+n,q.2+n)

def lower (b : Block) : ℚ :=
  let f k := corners (opposite b 0 2 k) (ringBox b k)
  600 + f 0 + f 1 + f 2 + sumPairs (fun i j =>
    residualQ .g5Flat (contact i j) (slopeQ .g5Flat (contact i j)) (TightPairBounds.pairBounds b i j))

private theorem concave_end {a b x s k m c : ℝ} (ha : a ≤ x) (hb : x ≤ b) (hc : 0 ≤ c)
    (hl : m ≤ k+s*a-c*a^2) (hu : m ≤ k+s*b-c*b^2) : m ≤ k+s*x-c*x^2 := by
  by_cases h : 0 ≤ s-c*(x+a)
  · nlinarith only [hl, mul_nonneg (sub_nonneg.mpr ha) h]
  · have h' : s-c*(x+b) ≤ 0 := by nlinarith only [le_of_not_ge h, mul_nonneg hc (sub_nonneg.mpr (ha.trans hb))]
    nlinarith only [hu, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb) h']

private theorem corners_le {p q : Interval} {x y : ℝ}
    (hp : (p.1 : ℝ) ≤ x ∧ x ≤ p.2) (hq : (q.1 : ℝ) ≤ y ∧ y ≤ q.2) :
    (corners p q : ℝ) ≤ quad x y := by
  have passY (t : ℝ) (h₁ : (corners p q : ℝ) ≤ quad t q.1)
      (h₂ : (corners p q : ℝ) ≤ quad t q.2) : (corners p q : ℝ) ≤ quad t y := by
    convert concave_end (m := (corners p q : ℝ)) (s := 110*t) (k := -25*t^2) (c := 20) hq.1 hq.2 (by norm_num) (by unfold quad at h₁; linarith only [h₁]) (by unfold quad at h₂; linarith only [h₂]) using 1 <;> unfold quad <;> ring
  have h₁ : (corners p q : ℝ) ≤ quad (p.1 : ℝ) y := by
    apply passY <;> simp [corners, quad, le_min_iff, min_le_iff]
  have h₂ : (corners p q : ℝ) ≤ quad (p.2 : ℝ) y := by
    apply passY <;> simp [corners, quad, le_min_iff, min_le_iff]
  unfold quad at *
  have := concave_end (m := (corners p q : ℝ)) (s := 110*y) (k := -20*y^2) (c := 25) hp.1 hp.2 (by norm_num)
    (by linarith only [h₁]) (by linarith only [h₂])
  linarith only [this]

private theorem sphere_sq (v : UnitSphere) :
    (v : E3) 0 ^ 2 + (v : E3) 1 ^ 2 + (v : E3) 2 ^ 2 = 1 := by
  have h := chord_base_eq_dot v v
  rw [chordSq_self] at h
  nlinarith only [h]

theorem sound {b : Block} (h : decide (tbpQ .g5Flat < lower b) = true) : StrictOnBlock .g5Flat b := by
  intro x hx _
  let X := avatar (parametersOf x)
  let P (k : Fin 3) := (X 0 : E3) k + (X 2 : E3) k
  let Q (k : Fin 3) := (X 1 : E3) k + (X 3 : E3) k + (X 4 : E3) k
  have hQ (k : Fin 3) : ((ringBox b k).1 : ℝ) ≤ Q k ∧ Q k ≤ (ringBox b k).2 := by
    have hm := opposite_mem hx 1 3 k
    have hn : (TightPairBounds.northComponent k : ℝ) = (X 4 : E3) k := by
      change _ = (northPole : E3) k
      rw [northPole_val]; fin_cases k <;> norm_num [TightPairBounds.northComponent, SphericalGeometry.vec3]
    simp only [ringBox, Rat.cast_add, hn, Q]
    exact ⟨add_le_add hm.1 le_rfl, add_le_add hm.2 le_rfl⟩
  have hk (k : Fin 3) := corners_le (x := P k) (opposite_mem hx 0 2 k) (hQ k)
  have ht (i j : Fin 5) : 0 ≤ contact i j := by unfold contact; split_ifs <;> norm_num
  have hp (i j : Fin 5) := pair_bound .g5Flat hx i j (ht i j)
  have hs := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add (hp 0 1) (hp 0 2)) (hp 0 3)) (hp 0 4)) (hp 1 2)) (hp 1 3)) (hp 1 4)) (hp 2 3)) (hp 2 4)) (hp 3 4)
  have dotId (i j : Fin 5) := chord_base_eq_dot (X i) (X j)
  have hsphere (i : Fin 5) := sphere_sq (X i)
  have hE : energy PotentialId.g5Flat.potential X = sumPairs (fun i j => PotentialId.g5Flat.potential (chordSq (X i) (X j))) := by rw [sumPairs_eq]; rfl
  change energy PotentialId.g5Flat.potential tbp < energy PotentialId.g5Flat.potential X
  rw [← tbp_cast, hE]
  apply lt_of_lt_of_le (Rat.cast_lt (K := ℝ) |>.mpr (of_decide_eq_true h))
  simp only [lower, sumPairs, Rat.cast_add, Rat.cast_ofNat]
  have hb := add_le_add (add_le_add (hk 0) (hk 1)) (hk 2)
  dsimp only [P, Q, quad] at hb
  dsimp only [X] at hb dotId hsphere ⊢
  norm_num [contact, PairTangent.slope] at hs ⊢
  linear_combination hs + hb + 25*(dotId 0 2) + 20*(dotId 1 3) + 20*(dotId 1 4) + 20*(dotId 3 4) -
    55*(dotId 0 1) - 55*(dotId 0 3) - 55*(dotId 0 4) - 55*(dotId 1 2) - 55*(dotId 2 3) - 55*(dotId 2 4) +
    (-25)*(hsphere 0) - 25*(hsphere 2) - 20*(hsphere 1) - 20*(hsphere 3) - 20*(hsphere 4)

end FivePointEnergy.Tasks.G6.FlatBipyramidBound
