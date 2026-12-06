module

public import FivePointEnergy.Tasks.G6.FrameDeterminant
public import FivePointEnergy.Tasks.G6.LocalNormalForm.ShapeIntervals
import all FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.PairInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Enclose the projected frame determinant using the chart's pair-base intervals. -/

open scoped InnerProductSpace

@[expose] public section

namespace FivePointEnergy.Tasks.G6.FrameDeterminantBounds

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open LocalNormalForm
open FrameDeterminant (projectedPairDet frame_of_determinant_euclidean)
open Batches.g4_root0_0022020.PairInterval (Interval square square_mem mulBounds mulBounds_mem)

def axialDifference (b : Block) (j : Fin 5) : Interval :=
  let left := pairBounds b 0 j
  let right := pairBounds b 2 j
  (left.1 - right.2, left.2 - right.1)

private theorem axialDifference_mem {b : Block} {x : Configuration} (hx : Contains b x)
    (s : PoleAxis (point x 0) (point x 2)) (j : Fin 5) :
    ((axialDifference b j).1 : ℝ) ≤ 4 * s.halfLength * ⟪point x j, s.direction⟫_ℝ ∧
      4 * s.halfLength * ⟪point x j, s.direction⟫_ℝ ≤ ((axialDifference b j).2 : ℝ) := by
  have hdiff : base (point x 0) (point x j) - base (point x 2) (point x j) =
      4 * s.halfLength * ⟪point x j, s.direction⟫_ℝ := by
    unfold base
    rw [congrArg (fun v : E3 => ⟪v, point x j⟫_ℝ) s.left_eq,
      congrArg (fun v : E3 => ⟪v, point x j⟫_ℝ) s.right_eq]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_comm s.direction (point x j)]
    ring
  rw [← hdiff]
  have hl := base_mem hx 0 j
  have hr := base_mem hx 2 j
  simpa only [axialDifference, Rat.cast_sub] using
    And.intro (sub_le_sub hl.1 hr.2) (sub_le_sub hl.2 hr.1)

def axisInverse (b : Block) : Interval :=
  (1 / (16 * (halfLengthSqBounds b).2), 1 / (16 * (halfLengthSqBounds b).1))

private theorem axisInverse_mem {b : Block} {x : Configuration} (hx : Contains b x)
    (s : PoleAxis (point x 0) (point x 2)) (hr : 0 < (halfLengthSqBounds b).1) :
    ((axisInverse b).1 : ℝ) ≤ 1 / (16 * s.halfLength^2) ∧
      1 / (16 * s.halfLength^2) ≤ ((axisInverse b).2 : ℝ) := by
  have h := halfLengthSq_mem hx s
  have hlo : (0 : ℝ) < 16 * (halfLengthSqBounds b).1 :=
    mul_pos (by norm_num) (Rat.cast_pos.mpr hr)
  have hmid : (0 : ℝ) < 16 * s.halfLength^2 := by positivity [s.halfLength_pos]
  simp only [axisInverse, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_one]
  exact ⟨one_div_le_one_div_of_le hmid (by linarith only [h.2]),
    one_div_le_one_div_of_le hlo (by linarith only [h.1])⟩

def axialProduct (b : Block) (i j : Fin 5) : Interval :=
  mulBounds (mulBounds (axialDifference b i) (axialDifference b j)) (axisInverse b)

private theorem axialProduct_mem {b : Block} {x : Configuration} (hx : Contains b x)
    (s : PoleAxis (point x 0) (point x 2)) (hr : 0 < (halfLengthSqBounds b).1) (i j : Fin 5) :
    ((axialProduct b i j).1 : ℝ) ≤ ⟪point x i, s.direction⟫_ℝ * ⟪point x j, s.direction⟫_ℝ ∧
      ⟪point x i, s.direction⟫_ℝ * ⟪point x j, s.direction⟫_ℝ ≤ ((axialProduct b i j).2 : ℝ) := by
  have hp := mulBounds_mem (mulBounds_mem (axialDifference_mem hx s i) (axialDifference_mem hx s j))
    (axisInverse_mem hx s hr)
  have hh : (4 * s.halfLength * ⟪point x i, s.direction⟫_ℝ) *
      (4 * s.halfLength * ⟪point x j, s.direction⟫_ℝ) * (1 / (16 * s.halfLength^2)) =
      ⟪point x i, s.direction⟫_ℝ * ⟪point x j, s.direction⟫_ℝ := by
    field_simp [s.halfLength_pos.ne']
    ring
  rw [hh] at hp
  exact hp

def projectedInner (b : Block) (i j : Fin 5) : Interval :=
  let d := pairBounds b i j
  let z := axialProduct b i j
  ((d.1 - 2)/2 - z.2, (d.2 - 2)/2 - z.1)

private theorem projectedInner_mem {b : Block} {x : Configuration} (hx : Contains b x)
    (s : PoleAxis (point x 0) (point x 2)) (hr : 0 < (halfLengthSqBounds b).1) (i j : Fin 5) :
    let t := ⟪point x i, point x j⟫_ℝ - ⟪point x i, s.direction⟫_ℝ * ⟪point x j, s.direction⟫_ℝ
    ((projectedInner b i j).1 : ℝ) ≤ t ∧ t ≤ ((projectedInner b i j).2 : ℝ) := by
  have hb := base_mem hx i j
  have hz := axialProduct_mem hx s hr i j
  simp only [projectedInner, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat]
  unfold base at hb
  constructor
  · linarith only [hb.1, hz.2]
  · linarith only [hb.2, hz.1]

def pairLower (b : Block) (i j : Fin 5) : ℚ :=
  let p := projectedInner b i j
  (1 - axialSqUpper b i) * (1 - axialSqUpper b j) - (square p.1 p.2).2

theorem pairLower_le {b : Block} {x : Configuration} (hx : Contains b x)
    (s : PoleAxis (point x 0) (point x 2)) (hr : 0 < (halfLengthSqBounds b).1) (i j : Fin 5) :
    (pairLower b i j : ℝ) ≤ projectedPairDet s.direction (point x i) (point x j) := by
  have hp := projectedInner_mem hx s hr i j
  have hs := (square_mem hp.1 hp.2).2
  have hi := sub_le_sub_left (axialSq_le hx s hr i) 1
  have hj := sub_le_sub_left (axialSq_le hx s hr j) 1
  have hn (k : Fin 5) : (0 : ℝ) ≤ 1 - axialSqUpper b k := by
    apply sub_nonneg.mpr
    simp only [axialSqUpper, Rat.cast_min, Rat.cast_one]
    exact min_le_left _ _
  simp only [pairLower, Rat.cast_sub, Rat.cast_mul, Rat.cast_one, projectedPairDet, point_unit, one_pow]
  have hprod := mul_le_mul hi hj (hn j) ((hn i).trans hi)
  exact sub_le_sub hprod hs

def lower (b : Block) : ℚ := pairLower b 1 3 + pairLower b 1 4 + pairLower b 3 4

theorem frame_le {b : Block} {x : Configuration} (hx : Contains b x)
    (s : PoleAxis (point x 0) (point x 2)) (hr : 0 < (halfLengthSqBounds b).1) (f : ℚ)
    (hf : f ≤ 3/2) (h : f * (3-f) ≤ lower b)
    (u : E3) (hu : ⟪u, s.direction⟫_ℝ = 0) :
    (f : ℝ) * ‖u‖^2 ≤ dotSquareSum (point x 1) (point x 3) (point x 4) u := by
  have hsum : (lower b : ℝ) ≤ projectedPairDet s.direction (point x 1) (point x 3) +
      projectedPairDet s.direction (point x 1) (point x 4) +
      projectedPairDet s.direction (point x 3) (point x 4) := by
    simp only [lower, Rat.cast_add]
    exact add_le_add (add_le_add (pairLower_le hx s hr 1 3) (pairLower_le hx s hr 1 4))
      (pairLower_le hx s hr 3 4)
  have h' : (f : ℝ) * (3-f) ≤ (lower b : ℝ) := by exact_mod_cast h
  have hf' : (f : ℝ) ≤ 3/2 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hf
  exact frame_of_determinant_euclidean s.direction u (point x 1) (point x 3) (point x 4) f
    s.direction_unit ((real_inner_comm _ _).trans hu) (point_unit _ _) (point_unit _ _) (point_unit _ _)
    hf' (h'.trans hsum)

end FivePointEnergy.Tasks.G6.FrameDeterminantBounds
