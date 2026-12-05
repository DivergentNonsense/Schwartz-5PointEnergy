module

public import FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.PairInterval
import all FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.PairInterval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Tight stereographic intervals for chart coordinates in [-1,1].
The same enclosures bound each pair and the centroid of the configuration. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.TightPairBounds

open scoped BigOperators
open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.PairInterval
  (Interval square square_mem square_nonneg normBounds sumSquares_mem sumSquares_nonneg
    coordBounds coordBounds_mem mulBounds mulBounds_mem chord_base_eq_dot planarChordBounds
    planarChordBounds_mem northBounds northBounds_mem)

def pointNorm (x : ℚ) (o : Interval) : Interval :=
  (x^2 + o.1, x^2 + o.2)

def coordinate (lo hi : ℚ) (n o : Interval) : Interval :=
  if -1 ≤ lo ∧ hi ≤ 1 then
    ((coordBounds lo lo (pointNorm lo o)).1, (coordBounds hi hi (pointNorm hi o)).2)
  else
    coordBounds lo hi n

private theorem coordinate_mono {a x q : ℝ} (ha : -1 ≤ a) (hx : x ≤ 1) (hax : a ≤ x) (hq : 0 ≤ q) :
    2*a/(1+a^2+q) ≤ 2*x/(1+x^2+q) := by
  have ha' : |a| ≤ 1 := abs_le.mpr ⟨ha, hax.trans hx⟩
  have hx' : |x| ≤ 1 := abs_le.mpr ⟨ha.trans hax, hx⟩
  have habs : |a| * |x| ≤ 1 := by
    simpa using mul_le_mul ha' hx' (abs_nonneg x) (show (0 : ℝ) ≤ 1 from zero_le_one)
  have hprod : a*x ≤ 1 := (le_abs_self _).trans (by simpa only [abs_mul] using habs)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hm := mul_nonneg (sub_nonneg.mpr hax) (show 0 ≤ 1 + q - a*x by linarith only [hq, hprod])
  nlinarith only [hm]

private theorem pointCoord_mem (x : ℚ) {o : Interval} {q : ℝ}
    (h0 : 0 ≤ (o.1 : ℝ)) (ha : (o.1 : ℝ) ≤ q) (hb : q ≤ (o.2 : ℝ)) :
    (((coordBounds x x (pointNorm x o)).1 : ℚ) : ℝ) ≤ 2*(x : ℝ)/(1+(x : ℝ)^2+q) ∧
      2*(x : ℝ)/(1+(x : ℝ)^2+q) ≤ (((coordBounds x x (pointNorm x o)).2 : ℚ) : ℝ) := by
  have hnorm : 0 ≤ ((pointNorm x o).1 : ℝ) := by
    simp only [pointNorm, Rat.cast_add, Rat.cast_pow]
    positivity
  have hlo : ((pointNorm x o).1 : ℝ) ≤ (x : ℝ)^2 + q := by
    simp only [pointNorm, Rat.cast_add, Rat.cast_pow]
    exact add_le_add le_rfl ha
  have hhi : (x : ℝ)^2 + q ≤ ((pointNorm x o).2 : ℝ) := by
    simp only [pointNorm, Rat.cast_add, Rat.cast_pow]
    exact add_le_add le_rfl hb
  simpa only [add_assoc] using coordBounds_mem le_rfl le_rfl hnorm hlo hhi

private theorem coordinate_mem {lo hi : ℚ} {n o : Interval} {x q : ℝ}
    (hlo : (lo : ℝ) ≤ x) (hhi : x ≤ (hi : ℝ))
    (hn0 : 0 ≤ (n.1 : ℝ)) (hnlo : (n.1 : ℝ) ≤ x^2+q) (hnhi : x^2+q ≤ (n.2 : ℝ))
    (ho0 : 0 ≤ (o.1 : ℝ)) (holo : (o.1 : ℝ) ≤ q) (hohi : q ≤ (o.2 : ℝ)) :
    ((coordinate lo hi n o).1 : ℝ) ≤ 2*x/(1+x^2+q) ∧
      2*x/(1+x^2+q) ≤ ((coordinate lo hi n o).2 : ℝ) := by
  by_cases h : -1 ≤ lo ∧ hi ≤ 1
  · have ha : (-1 : ℝ) ≤ lo := by exact_mod_cast h.1
    have hb : (hi : ℝ) ≤ 1 := by exact_mod_cast h.2
    have hq := ho0.trans holo
    have hl := pointCoord_mem lo ho0 holo hohi
    have hr := pointCoord_mem hi ho0 holo hohi
    simp only [coordinate, ite_eq_left h]
    exact ⟨hl.1.trans (coordinate_mono ha (hhi.trans hb) hlo hq),
      (coordinate_mono (ha.trans hlo) hb hhi hq).trans hr.2⟩
  · simpa only [coordinate, ite_eq_right h, add_assoc] using coordBounds_mem hlo hhi hn0 hnlo hnhi

def stereo (r : Rect) : Fin 3 → Interval :=
  let n := normBounds r
  ![coordinate r.xlo r.xhi n (square r.ylo r.yhi),
    coordinate r.ylo r.yhi n (square r.xlo r.xhi),
    (1 - 2 / (1 + n.1), 1 - 2 / (1 + n.2))]

theorem stereo_mem {r : Rect} {z : ℝ × ℝ} (hz : r.Contains z) (k : Fin 3) :
    let u : E3 := inverseStereo (plane z.1 z.2)
    ((stereo r k).1 : ℝ) ≤ u k ∧ u k ≤ ((stereo r k).2 : ℝ) := by
  obtain ⟨hx₀, hx₁, hy₀, hy₁⟩ := hz
  have hn := sumSquares_mem hx₀ hx₁ hy₀ hy₁
  have hn0 : (0 : ℝ) ≤ ((normBounds r).1 : ℝ) :=
    Rat.cast_nonneg.mpr (sumSquares_nonneg _ _ _ _)
  have hx := square_mem hx₀ hx₁
  have hy := square_mem hy₀ hy₁
  have hx0 : (0 : ℝ) ≤ ((square r.xlo r.xhi).1 : ℝ) := Rat.cast_nonneg.mpr (square_nonneg _ _)
  have hy0 : (0 : ℝ) ≤ ((square r.ylo r.yhi).1 : ℝ) := Rat.cast_nonneg.mpr (square_nonneg _ _)
  have hnlo : ((normBounds r).1 : ℝ) ≤ z.1^2 + z.2^2 := hn.1
  have hnhi : z.1^2 + z.2^2 ≤ ((normBounds r).2 : ℝ) := hn.2
  fin_cases k
  · change ((stereo r 0).1 : ℝ) ≤ (inverseStereo (plane z.1 z.2) : E3) 0 ∧
      (inverseStereo (plane z.1 z.2) : E3) 0 ≤ ((stereo r 0).2 : ℝ)
    simpa only [stereo, Matrix.cons_val_zero, inverseStereo_coord_zero, plane_zero, plane_one,
      plane_norm_sq, ← add_assoc]
      using coordinate_mem hx₀ hx₁ hn0 hnlo hnhi hy0 hy.1 hy.2
  · change ((stereo r 1).1 : ℝ) ≤ (inverseStereo (plane z.1 z.2) : E3) 1 ∧
      (inverseStereo (plane z.1 z.2) : E3) 1 ≤ ((stereo r 1).2 : ℝ)
    simpa only [stereo, Matrix.cons_val_one, Matrix.cons_val_zero, inverseStereo_coord_one,
      plane_zero, plane_one, plane_norm_sq, add_assoc, add_comm (z.2^2) (z.1^2)] using
      coordinate_mem hy₀ hy₁ hn0 (by simpa only [add_comm (z.1^2) (z.2^2)] using hnlo)
        (by simpa only [add_comm (z.1^2) (z.2^2)] using hnhi) hx0 hx.1 hx.2
  · change ((1 - 2 / (1 + (normBounds r).1) : ℚ) : ℝ) ≤ (inverseStereo (plane z.1 z.2) : E3) 2 ∧
      (inverseStereo (plane z.1 z.2) : E3) 2 ≤ ((1 - 2 / (1 + (normBounds r).2) : ℚ) : ℝ)
    simp only [inverseStereo_coord_two, plane_norm_sq, plane_zero, plane_one,
      Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_ofNat, Rat.cast_add]
    constructor <;> apply sub_le_sub_left
    · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (add_le_add le_rfl hnlo)
    · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (add_le_add le_rfl hnhi)

def planar (r s : Rect) : Interval :=
  let chord := planarChordBounds r s
  let terms (k : Fin 3) := mulBounds (stereo r k) (stereo s k)
  (max chord.1 (2 + 2 * ∑ k, (terms k).1), min chord.2 (2 + 2 * ∑ k, (terms k).2))

private theorem planar_mem {r s : Rect} {z w : ℝ × ℝ} (hz : r.Contains z) (hw : s.Contains w) :
    let p := inverseStereo (plane z.1 z.2)
    let q := inverseStereo (plane w.1 w.2)
    ((planar r s).1 : ℝ) ≤ 4 - chordSq p q ∧ 4 - chordSq p q ≤ ((planar r s).2 : ℝ) := by
  have h := planarChordBounds_mem hz hw
  have hs (k : Fin 3) := mulBounds_mem (stereo_mem hz k) (stereo_mem hw k)
  have hlo := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => (hs k).1)
  have hhi := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => (hs k).2)
  simp only [Fin.sum_univ_three] at hlo hhi
  simp only [planar, Rat.cast_max, Rat.cast_min, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat,
    Fin.sum_univ_three]
  refine ⟨max_le h.1 ?_, le_min h.2 ?_⟩ <;> rw [chord_base_eq_dot]
  · linarith only [hlo]
  · linarith only [hhi]

def pairBounds (b : Block) (i j : Fin 5) : Interval :=
  Fin.lastCases (Fin.lastCases (4, 4) (fun u => northBounds (b u)) i)
    (fun v => Fin.lastCases (northBounds (b v)) (fun u => planar (b u) (b v)) i) j

theorem pairBounds_mem {b : Block} {x : Configuration} (hx : Contains b x) (i j : Fin 5) :
    let X := avatar (parametersOf x)
    ((pairBounds b i j).1 : ℝ) ≤ 4 - chordSq (X i) (X j) ∧
      4 - chordSq (X i) (X j) ≤ ((pairBounds b i j).2 : ℝ) := by
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · simp only [pairBounds, Fin.lastCases_last, avatar_last, chordSq_self, sub_zero]
    norm_num
  · simp only [pairBounds, Fin.lastCases_last, Fin.lastCases_castSucc, avatar_last, avatar_castSucc,
      parametersOf]
    rw [chordSq_comm]
    exact northBounds_mem (hx _)
  · simpa only [pairBounds, Fin.lastCases_last, Fin.lastCases_castSucc, avatar_last, avatar_castSucc,
      parametersOf] using northBounds_mem (hx _)
  · simpa only [pairBounds, Fin.lastCases_last, Fin.lastCases_castSucc, avatar_last, avatar_castSucc,
      parametersOf] using planar_mem (hx _) (hx _)

def intervals (b : Block) : List Interval :=
  [pairBounds b 0 1, pairBounds b 0 2, pairBounds b 0 3, pairBounds b 0 4,
   pairBounds b 1 2, pairBounds b 1 3, pairBounds b 1 4,
   pairBounds b 2 3, pairBounds b 2 4, pairBounds b 3 4]

def northComponent (k : Fin 3) : ℚ := if k = 2 then 1 else 0

def centroid (b : Block) (k : Fin 3) : Interval :=
  ((∑ i : Fin 4, (stereo (b i) k).1) + northComponent k,
   (∑ i : Fin 4, (stereo (b i) k).2) + northComponent k)

private theorem northComponent_eq (k : Fin 3) :
    (northComponent k : ℝ) = (northPole : E3) k := by
  rw [northPole_val]
  fin_cases k <;> norm_num [northComponent, SphericalGeometry.vec3]

theorem centroid_mem {b : Block} {x : Configuration} (hx : Contains b x) (k : Fin 3) :
    let X := avatar (parametersOf x)
    let s := (∑ i : Fin 5, (X i : E3)) k
    ((centroid b k).1 : ℝ) ≤ s ∧ s ≤ ((centroid b k).2 : ℝ) := by
  intro X s
  have hs (i : Fin 4) := stereo_mem (hx i) k
  have hlo := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (hs i).1
  have hhi := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (hs i).2
  have hsum (Y : Fin 4 → E3) : (∑ i, Y i) k = ∑ i, Y i k :=
    map_sum (EuclideanSpace.proj k) Y Finset.univ
  change ((centroid b k).1 : ℝ) ≤ (∑ i : Fin 5, (X i : E3)) k ∧
    (∑ i : Fin 5, (X i : E3)) k ≤ ((centroid b k).2 : ℝ)
  rw [Fin.sum_univ_castSucc]
  simp only [centroid, Rat.cast_add, Rat.cast_sum, northComponent_eq, PiLp.add_apply, hsum,
    X, avatar_last, avatar_castSucc, parametersOf]
  exact ⟨add_le_add hlo le_rfl, add_le_add hhi le_rfl⟩

def firstMoment (b : Block) : ℚ :=
  15 + ∑ k : Fin 3, (square (centroid b k).1 (centroid b k).2).1

theorem firstMoment_le {b : Block} {x : Configuration} (hx : Contains b x) :
    (firstMoment b : ℝ) ≤ energy (G 1) (avatar (parametersOf x)) := by
  rw [energy_G1_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [firstMoment, Rat.cast_add, Rat.cast_ofNat, Rat.cast_sum, Nat.cast_ofNat]
  have h := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
    (square_mem (centroid_mem hx k).1 (centroid_mem hx k).2).1
  norm_num at h ⊢
  exact h

end FivePointEnergy.Tasks.G6.TightPairBounds
