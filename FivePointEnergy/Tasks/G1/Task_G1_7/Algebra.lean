module

public import FivePointEnergy.Tasks.G1.Task_G1_1
public import FivePointEnergy.Shared.PositiveDominance
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact polynomial factor and the positive-dominance rows for G1-7. -/

@[expose] public section

open scoped BigOperators
open Polynomial

namespace FivePointEnergy.Tasks.G1.Task_G1_7.Certificate

open FivePointEnergy.TaskStatements.G1

/-- A quadratic in the exponent parameter. -/
structure Quad where
  constant : ℤ
  linear : ℤ
  square : ℤ
  deriving DecidableEq

/-- Coefficients of `1`, `(2/3)^(s/2)` and `(1/2)^(s/2)`, respectively. -/
structure Row where
  one : Quad
  twoThirds : Quad
  half : Quad
  deriving DecidableEq

noncomputable def Quad.eval (q : Quad) (s : ℝ) : ℝ := q.constant + q.linear * s + q.square * s ^ 2

noncomputable def Row.evalAt (r : Row) (s u v : ℝ) : ℝ :=
  r.one.eval s + r.twoThirds.eval s * u + r.half.eval s * v

noncomputable def u (s : ℝ) : ℝ := (2 / 3 : ℝ) ^ (s / 2)
noncomputable def v (s : ℝ) : ℝ := (1 / 2 : ℝ) ^ (s / 2)
noncomputable def scale (s : ℝ) : ℝ := (2 : ℝ) ^ (-s / 2) / 268536

noncomputable def Row.eval (r : Row) (s : ℝ) : ℝ := r.evalAt s (u s) (v s)

def Quad.add (p q : Quad) : Quad :=
  ⟨p.constant + q.constant, p.linear + q.linear, p.square + q.square⟩

def Quad.mul (n : ℤ) (q : Quad) : Quad := ⟨n * q.constant, n * q.linear, n * q.square⟩

def Row.add (p q : Row) : Row := ⟨p.one.add q.one, p.twoThirds.add q.twoThirds, p.half.add q.half⟩

def Row.mul (n : ℤ) (r : Row) : Row := ⟨r.one.mul n, r.twoThirds.mul n, r.half.mul n⟩

instance : Inhabited Quad := ⟨⟨0, 0, 0⟩⟩
instance : Inhabited Row := ⟨⟨default, default, default⟩⟩

@[simp] theorem Row.eval_add (p q : Row) (s : ℝ) : (p.add q).eval s = p.eval s + q.eval s := by
  simp only [Row.add, Quad.add, Row.eval, Row.evalAt, Quad.eval, Int.cast_add]
  ring

@[simp] theorem Row.eval_mul (n : ℤ) (q : Row) (s : ℝ) : (q.mul n).eval s = n * q.eval s := by
  simp only [Row.mul, Quad.mul, Row.eval, Row.evalAt, Quad.eval, Int.cast_mul]
  ring

@[simp] theorem Row.eval_default (s : ℝ) : (default : Row).eval s = 0 := by
  simp [default, Row.eval, Row.evalAt, Quad.eval]

/-- Integer rows of the factor after dividing out the common positive multiplier `scale s`. -/
def betaRows : Fin 9 → Row := ![
  ⟨⟨-353760, 17016, 0⟩, ⟨-2012160, 262912, 0⟩, ⟨2365920, 134268, 0⟩⟩,
  ⟨⟨506520, 19674, -2127⟩, ⟨-733440, -2496, -32864⟩, ⟨226920, -94338, 0⟩⟩,
  ⟨⟨699480, -26838, -327⟩, ⟨-539520, -100896, -12880⟩, ⟨-159960, -37986, 0⟩⟩,
  ⟨⟨795960, -50094, 573⟩, ⟨-442560, -150096, -2888⟩, ⟨-353400, -9810, 0⟩⟩,
  ⟨⟨233160, -31602, 1023⟩, ⟨-153120, -31256, 2108⟩, ⟨-80040, 4278, 0⟩⟩,
  ⟨⟨104520, -14610, 495⟩, ⟨-68640, -13720, 1020⟩, ⟨-35880, 2070, 0⟩⟩,
  ⟨⟨40200, -6114, 231⟩, ⟨-26400, -4952, 476⟩, ⟨-13800, 966, 0⟩⟩,
  ⟨⟨8040, -1866, 99⟩, ⟨-5280, -568, 204⟩, ⟨-2760, 414, 0⟩⟩,
  ⟨⟨-8040, 258, 33⟩, ⟨5280, 1624, 68⟩, ⟨2760, 138, 0⟩⟩]

noncomputable def beta (s : ℝ) : Polynomial ℝ :=
  ∑ i : Fin 9, C (scale s * (betaRows i).eval s) * X ^ i.val

theorem scale_pos (s : ℝ) : 0 < scale s := by
  unfold scale
  positivity

private theorem three_rpow (s : ℝ) : (3 : ℝ) ^ (-s / 2) = (2 : ℝ) ^ (-s / 2) * u s := by
  rw [u, Real.div_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 3),
    show -s / 2 = -(s / 2) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne',
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _).ne']

private theorem four_rpow (s : ℝ) : (4 : ℝ) ^ (-s / 2) = (2 : ℝ) ^ (-s / 2) * v s := by
  rw [v, show (1 / 2 : ℝ) = 2 / 4 by norm_num,
    Real.div_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 4),
    show -s / 2 = -(s / 2) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne',
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) _).ne']

set_option maxHeartbeats 3000000 in
theorem factor (s : ℝ) : psi s (interpolant .middle s) = (X - 1) * (X - 2) * beta s := by
  apply Polynomial.funext
  intro t
  rw [Task_G1_1.interpolant_middle_form]
  simp [psi, beta, coeff, rhs, Case.inverseRows, Case.matrixScale, betaRows,
    Row.eval, Row.evalAt, Quad.eval, scale, Fin.sum_univ_succ,
    Polynomial.derivative_mul, Polynomial.eval_ofNat]
  rw [three_rpow s, four_rpow s]
  ring

/-- Coefficients of `(β'' - β') / scale`. -/
def gammaRow (j : Fin 8) : Row :=
  let b1 := betaRows ⟨j.val + 1, by omega⟩
  let b2 := if h : j.val + 2 < 9 then betaRows ⟨j.val + 2, h⟩ else default
  (b2.mul ((j.val + 2) * (j.val + 1))).add (b1.mul (-((j.val : ℤ) + 1)))

def sumRows (f : Fin 8 → Row) : Row := (List.ofFn f).foldr Row.add default

@[simp] theorem sumRows_eval (f : Fin 8 → Row) (s : ℝ) :
    (sumRows f).eval s = ∑ i : Fin 8, (f i).eval s := by
  simp [sumRows, List.ofFn_succ, Fin.sum_univ_succ]

/-- Coefficient of `w^j` after substituting `t = (k+w)/4`, multiplied by `4^7`. -/
def affineRow (k : Fin 16) (j : Fin 8) : Row := sumRows fun i =>
  if j.val ≤ i.val then
    (gammaRow i).mul ((Nat.choose i.val j.val : ℤ) * (k.val : ℤ) ^ (i.val - j.val) *
      4 ^ (7 - i.val))
  else default

def prefixRow (k : Fin 16) (j : Fin 8) : Row :=
  sumRows fun i => if i ≤ j then affineRow k i else default

def leftRow : Row := (betaRows 1).mul (-1)

def rightRow : Row := sumRows fun i =>
  (betaRows ⟨i.val + 1, by omega⟩).mul (((i.val : ℤ) + 1) * 4 ^ i.val)

set_option maxHeartbeats 2000000 in
theorem gamma_eq (s t : ℝ) :
    ((beta s).derivative.derivative - (beta s).derivative).eval t =
      scale s * ∑ i : Fin 8, (gammaRow i).eval s * t ^ i.val := by
  simp [beta, gammaRow, Fin.sum_univ_succ, Polynomial.derivative_add, Polynomial.derivative_mul]
  ring

theorem left_eq (s : ℝ) : -(beta s).derivative.eval 0 = scale s * leftRow.eval s := by
  simp [beta, leftRow, Fin.sum_univ_succ, Polynomial.derivative_add, Polynomial.derivative_mul]

theorem right_eq (s : ℝ) : (beta s).derivative.eval 4 = scale s * rightRow.eval s := by
  simp [beta, rightRow, Fin.sum_univ_succ, Polynomial.derivative_add, Polynomial.derivative_mul]
  ring

set_option maxHeartbeats 3000000 in
theorem affine_eq (s w : ℝ) (k : Fin 16) :
    (4 : ℝ) ^ 7 * (∑ i : Fin 8, (gammaRow i).eval s * (((k : ℝ) + w) / 4) ^ i.val) =
      ∑ j : Fin 8, (affineRow k j).eval s * w ^ j.val := by
  unfold affineRow
  norm_num [Fin.sum_univ_succ, Nat.choose]
  ring

/-- The prefix checks imply positivity on the entire closed affine cell. -/
theorem gamma_cell_positive {s w : ℝ} (k : Fin 16) (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ j : Fin 8, 0 < (prefixRow k j).eval s) :
    0 < ((beta s).derivative.derivative - (beta s).derivative).eval (((k : ℝ) + w) / 4) := by
  classical
  let e : (Fin 1 → Fin 8) ≃ Fin 8 :=
    ⟨fun a => a 0, fun j _ => j, fun a => funext fun i => by
      rw [Subsingleton.elim i (0 : Fin 1)], fun _ => rfl⟩
  have sum_eval (f : Fin 8 → ℝ) : (∑ a : Fin 1 → Fin 8, f (a 0)) = ∑ j : Fin 8, f j :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  open FivePointEnergy.PositiveDominance in
  have hpos : 0 < evaluate (n := 1) (d := 7) Finset.univ
      (fun a => (affineRow k (a 0)).eval s) (fun _ => w) := by
    apply pos_of_prefix
    · intro i; exact hw
    · intro b
      have hb := h (b 0)
      simp only [prefixRow, sumRows_eval, prefixSum, Fin.forall_fin_one] at hb ⊢
      rw [sum_eval (fun j => if j ≤ b 0 then (affineRow k j).eval s else 0)]
      convert hb using 2
      split <;> simp_all
  have hs : 0 < (∑ j : Fin 8, (affineRow k j).eval s * w ^ j.val) := by
    have hraw : 0 < ∑ a : Fin 1 → Fin 8, (affineRow k (a 0)).eval s * w ^ (a 0).val := by
      simpa [FivePointEnergy.PositiveDominance.evaluate] using hpos
    exact sum_eval (fun j => (affineRow k j).eval s * w ^ j.val) ▸ hraw
  rw [← affine_eq] at hs
  rw [gamma_eq]
  exact mul_pos (scale_pos s) (pos_of_mul_pos_right hs (by norm_num))

end FivePointEnergy.Tasks.G1.Task_G1_7.Certificate
