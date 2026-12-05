module

public import FivePointEnergy.Tasks.G6.LocalNormalForm
public import FivePointEnergy.Tasks.G6.TightPairBounds
import all FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.PairInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact interval bounds for the length, axial coordinates and ring centroid. -/

open scoped BigOperators InnerProductSpace

@[expose] public section

namespace FivePointEnergy.Tasks.G6.LocalNormalForm

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open Batches.g4_root0_0022020.PairInterval (Interval square square_mem square_nonneg)

noncomputable def point (x : Configuration) (i : Fin 5) : E3 :=
  avatar (parametersOf x) i

theorem point_unit (x : Configuration) (i : Fin 5) : ‖point x i‖ = 1 :=
  SphericalGeometry.sphere_norm _

abbrev pairBounds := TightPairBounds.pairBounds

theorem base_mem {b : Block} {x : Configuration} (hx : Contains b x) (i j : Fin 5) :
    ((pairBounds b i j).1 : ℝ) ≤ base (point x i) (point x j) ∧
      base (point x i) (point x j) ≤ ((pairBounds b i j).2 : ℝ) := by
  rw [point, point, base_eq_chord]
  exact TightPairBounds.pairBounds_mem hx i j

def halfLengthSqBounds (b : Block) : Interval :=
  ((4 - (pairBounds b 0 2).2) / 4, (4 - (pairBounds b 0 2).1) / 4)

theorem halfLengthSq_mem {b : Block} {x : Configuration} (hx : Contains b x)
    (s : PoleAxis (point x 0) (point x 2)) :
    ((halfLengthSqBounds b).1 : ℝ) ≤ s.halfLength^2 ∧ s.halfLength^2 ≤ ((halfLengthSqBounds b).2 : ℝ) := by
  have hb := base_mem hx 0 2
  rw [s.base_eq] at hb
  simp only [halfLengthSqBounds, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat]
  constructor <;> linarith only [hb.1, hb.2, s.norm_eq]

def axialSqUpper (b : Block) (j : Fin 5) : ℚ :=
  let a := pairBounds b 0 j
  let c := pairBounds b 2 j
  min 1 ((square (a.1 - c.2) (a.2 - c.1)).2 / (16 * (halfLengthSqBounds b).1))

theorem axialSq_le {b : Block} {x : Configuration} (hx : Contains b x)
    (s : PoleAxis (point x 0) (point x 2)) (hr : 0 < (halfLengthSqBounds b).1) (j : Fin 5) :
    ⟪point x j, s.direction⟫_ℝ ^ 2 ≤ (axialSqUpper b j : ℝ) := by
  let a := point x 0
  let c := point x 2
  let u := point x j
  let q := ⟪u, s.direction⟫_ℝ
  have hdiff : base a u - base c u = 4 * s.halfLength * q := by
    unfold base
    rw [congrArg (fun v : E3 => ⟪v, u⟫_ℝ) s.left_eq,
      congrArg (fun v : E3 => ⟪v, u⟫_ℝ) s.right_eq]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left, q, real_inner_comm s.direction u]
    ring
  have ha := base_mem hx 0 j
  have hc := base_mem hx 2 j
  have hl := sub_le_sub ha.1 hc.2
  have hh := sub_le_sub ha.2 hc.1
  have hs := (square_mem (a := (pairBounds b 0 j).1 - (pairBounds b 2 j).2)
    (b := (pairBounds b 0 j).2 - (pairBounds b 2 j).1) (z := base a u - base c u)
    (by simpa only [a, c, u, Rat.cast_sub] using hl)
    (by simpa only [a, c, u, Rat.cast_sub] using hh)).2
  have hr' : (0 : ℝ) < (halfLengthSqBounds b).1 := Rat.cast_pos.mpr hr
  have hmono := mul_le_mul_of_nonneg_right (halfLengthSq_mem hx s).1 (sq_nonneg q)
  have hunit := abs_real_inner_le_norm u s.direction
  rw [point_unit, s.direction_unit, one_mul] at hunit
  have hq := pow_le_pow_left₀ (abs_nonneg q) hunit 2
  rw [sq_abs, one_pow] at hq
  simp only [axialSqUpper, Rat.cast_min, Rat.cast_one, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat]
  refine le_min hq ((le_div_iff₀ (by positivity)).mpr ?_)
  rw [hdiff] at hs
  nlinarith only [hs, hmono]

def axialUpper (b : Block) : ℚ :=
  axialSqUpper b 1 + axialSqUpper b 3 + axialSqUpper b 4

theorem axial_le {b : Block} {x : Configuration} (hx : Contains b x)
    (s : PoleAxis (point x 0) (point x 2)) (hr : 0 < (halfLengthSqBounds b).1) :
    dotSquareSum (point x 1) (point x 3) (point x 4) s.direction ≤ (axialUpper b : ℝ) := by
  simp only [dotSquareSum, axialUpper, Rat.cast_add]
  exact add_le_add (add_le_add (axialSq_le hx s hr 1) (axialSq_le hx s hr 3)) (axialSq_le hx s hr 4)

def ringCoordinate (b : Block) (k : Fin 3) : Interval :=
  let s := TightPairBounds.stereo (b 1) k
  let t := TightPairBounds.stereo (b 3) k
  (s.1 + t.1 + TightPairBounds.northComponent k, s.2 + t.2 + TightPairBounds.northComponent k)

def ringCentroidUpper (b : Block) : ℚ :=
  min ((pairBounds b 1 3).2 + (pairBounds b 1 4).2 + (pairBounds b 3 4).2 - 3)
    (∑ k : Fin 3, (square (ringCoordinate b k).1 (ringCoordinate b k).2).2)

theorem ringCentroid_le {b : Block} {x : Configuration} (hx : Contains b x) :
    ‖point x 1 + point x 3 + point x 4‖^2 ≤ (ringCentroidUpper b : ℝ) := by
  simp only [ringCentroidUpper, Rat.cast_min, Rat.cast_add, Rat.cast_sub, Rat.cast_ofNat]
  apply le_min
  · have hb (i j : Fin 5) := (base_mem hx i j).2
    have hsum := ringResidual_sum (point x 1) (point x 3) (point x 4) (point_unit _ _)
      (point_unit _ _) (point_unit _ _)
    simp only [ringResidual] at hsum
    dsimp only [base] at hb
    linarith only [hsum, hb 1 3, hb 1 4, hb 3 4]
  · rw [EuclideanSpace.real_norm_sq_eq, Rat.cast_sum]
    apply Finset.sum_le_sum
    intro k _
    have h1 := TightPairBounds.stereo_mem (hx 1) k
    have h3 := TightPairBounds.stereo_mem (hx 3) k
    have hN : (point x 4) k = (TightPairBounds.northComponent k : ℝ) := by
      change (northPole : E3) k = _
      rw [northPole_val]
      fin_cases k <;> norm_num [SphericalGeometry.vec3, TightPairBounds.northComponent]
    have h1' : ((TightPairBounds.stereo (b 1) k).1 : ℝ) ≤ point x 1 k ∧
        point x 1 k ≤ ((TightPairBounds.stereo (b 1) k).2 : ℝ) := h1
    have h3' : ((TightPairBounds.stereo (b 3) k).1 : ℝ) ≤ point x 3 k ∧
        point x 3 k ≤ ((TightPairBounds.stereo (b 3) k).2 : ℝ) := h3
    simp only [PiLp.add_apply]
    apply (square_mem (a := (ringCoordinate b k).1) (b := (ringCoordinate b k).2) ?_ ?_).2
    · simp only [ringCoordinate, Rat.cast_add, hN]
      exact add_le_add (add_le_add h1'.1 h3'.1) le_rfl
    · simp only [ringCoordinate, Rat.cast_add, hN]
      exact add_le_add (add_le_add h1'.2 h3'.2) le_rfl

end FivePointEnergy.Tasks.G6.LocalNormalForm
