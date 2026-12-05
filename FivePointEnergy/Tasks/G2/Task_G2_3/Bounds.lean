module

public import FivePointEnergy.Tasks.G2.Task_G2_3.Exact
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.NormNum

/-! Rational absolute bounds for centre values in `ℚ(√3)`. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G2.Task_G2_3

def sqrtThreeLo : ℚ := 17320508075688772935 / 10000000000000000000
def sqrtThreeHi : ℚ := 17320508075688772936 / 10000000000000000000

/-- The maximum of the absolute values at the endpoints of a rational enclosure of `√3`. -/
def absoluteBound (x : Quad) : ℚ :=
  max |x.re + x.im * sqrtThreeLo| |x.re + x.im * sqrtThreeHi|

private theorem sqrt_bounds : (sqrtThreeLo : ℝ) ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ (sqrtThreeHi : ℝ) := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  constructor
  · apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [hs]
    norm_num [sqrtThreeLo]
  · apply le_of_sq_le_sq _ (by norm_num [sqrtThreeHi])
    rw [hs]
    norm_num [sqrtThreeHi]

private theorem absolute_le_of_mem_interval {a b z : ℝ} (ha : a ≤ z) (hb : z ≤ b) :
    |z| ≤ max |a| |b| := by
  refine abs_le.mpr ⟨?_, hb.trans ((le_abs_self b).trans (le_max_right _ _))⟩
  exact (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le a).trans ha)

/-- The rational interval encloses the actual real evaluation, even for negative coefficients. -/
theorem abs_realValue_le (x : Quad) : |realValue x| ≤ (absoluteBound x : ℝ) := by
  simp only [realValue_eq, absoluteBound, Rat.cast_max, Rat.cast_abs, Rat.cast_add, Rat.cast_mul]
  obtain ⟨hlo, hhi⟩ := sqrt_bounds
  by_cases h : (0 : ℝ) ≤ x.im
  · exact absolute_le_of_mem_interval
      (add_le_add_right (mul_le_mul_of_nonneg_left hlo h) _)
      (add_le_add_right (mul_le_mul_of_nonneg_left hhi h) _)
  · rw [max_comm]
    exact absolute_le_of_mem_interval
      (add_le_add_right (mul_le_mul_of_nonpos_left hhi (le_of_not_ge h)) _)
      (add_le_add_right (mul_le_mul_of_nonpos_left hlo (le_of_not_ge h)) _)

/-- Distinct rational coefficient pairs give distinct real values. -/
theorem realValue_injective : Function.Injective realValue := by
  intro x y h
  rw [realValue_eq, realValue_eq] at h
  have him : x.im = y.im := by
    by_contra hne
    have hi : (x.im : ℝ) - (y.im : ℝ) ≠ 0 := by
      intro hz
      apply hne
      exact_mod_cast sub_eq_zero.mp hz
    have hrat : (((y.re - x.re) / (x.im - y.im) : ℚ) : ℝ) = Real.sqrt 3 := by
      push_cast
      apply (div_eq_iff hi).2
      linarith only [h]
    have hirr : Irrational (Real.sqrt 3) := Nat.Prime.irrational_sqrt Nat.prime_three
    exact hirr ⟨(y.re - x.re) / (x.im - y.im), hrat⟩
  have hre : (x.re : ℝ) = (y.re : ℝ) := by
    rw [him] at h
    exact add_right_cancel h
  ext
  · exact_mod_cast hre
  · exact him

end FivePointEnergy.Tasks.G2.Task_G2_3
