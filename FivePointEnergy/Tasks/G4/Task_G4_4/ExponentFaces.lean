module

public import FivePointEnergy.Tasks.G4.Task_G4_1
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer strict positivity from one exponent face using the sign of the normalized derivative. -/

@[expose] public section

noncomputable section

namespace FivePointEnergy.Tasks.G4.Task_G4_4.ExponentFaces

open FivePointEnergy.TaskStatements.G4
open FivePointEnergy.Tasks.G4.Task_G4_1

/-- Signed multiplicities after multiplying the energy difference by `2 ^ t`, where `s = 2*t`. -/
def weight : Fin 7 → ℝ := ![4, 2, 2, 1, 1, -3, -1]

def base (x y : ℝ) : Fin 7 → ℝ :=
  ![2 * crossBase x y, 2 * poleBase x, 2 * poleBase y,
    2 * oppositeBase x, 2 * oppositeBase y, 2 / 3, 1 / 2]

def normalized (x y t : ℝ) : ℝ := (∑ i, weight i * base x y i ^ t) - 6

def slope (x y t : ℝ) : ℝ := ∑ i, weight i * (base x y i ^ t * Real.log (base x y i))

private theorem base_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (i : Fin 7) :
    0 < base x y i := by
  fin_cases i <;> simp [base] <;> positivity [crossBase_pos (y := y) hx, poleBase_pos x, poleBase_pos y,
        oppositeBase_pos hx, oppositeBase_pos hy]

theorem normalized_eq {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) :
    normalized x y t = (2 : ℝ) ^ t * theta (2 * t) x y := by
  rw [theta, axis_energy _ _ _ (by positivity) hx hy, tbp_energy_riesz _ (by positivity)]
  simp [normalized, weight, base, Fin.sum_univ_succ, otherPairEnergy,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (crossBase_pos (y := y) hx).le,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (oppositeBase_pos hx).le,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (oppositeBase_pos hy).le,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (poleBase_pos x).le,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (poleBase_pos y).le]
  have fac (q : ℝ) (hq : 0 ≤ q) : (2 : ℝ) ^ t * q ^ t = (2*q) ^ t :=
    (Real.mul_rpow (by norm_num) hq).symm
  have h2 := fac (1/2) (by norm_num)
  have h3 := fac (1/3) (by norm_num)
  have h4 := fac (1/4) (by norm_num)
  norm_num at h2 h3 h4
  linarith only [h2, h3, h4]

theorem hasDerivAt_normalized {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : ℝ) :
    HasDerivAt (normalized x y) (slope x y t) t := by
  have h (i : Fin 7) := ((Real.hasStrictDerivAt_const_rpow (base_pos hx hy i) t).hasDerivAt).const_mul (weight i)
  exact (HasDerivAt.fun_sum fun i _ => h i).sub_const 6

theorem positive_of_upper {x y a b t : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 < a)
    (ht : t ∈ Set.Icc a b) (hface : 0 < theta (2*b) x y)
    (hs : ∀ u ∈ Set.Ioo a b, slope x y u ≤ 0) : 0 < theta (2*t) x y := by
  have hd := hasDerivAt_normalized hx hy
  have anti : AntitoneOn (normalized x y) (Set.Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Icc]
    exact fun u hu => (hd u).deriv ▸ hs u hu
  have hpos : 0 < normalized x y b := by
    rw [normalized_eq hx hy (ha.trans_le (ht.1.trans ht.2))]
    positivity
  have hle := anti ht (Set.right_mem_Icc.mpr (ht.1.trans ht.2)) ht.2
  rw [normalized_eq hx hy (ha.trans_le ht.1)] at hle
  exact (mul_pos_iff_of_pos_left (by positivity : 0 < (2:ℝ)^t)).mp (hpos.trans_le hle)

theorem positive_of_lower {x y a b t : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 < a)
    (ht : t ∈ Set.Icc a b) (hface : 0 < theta (2*a) x y)
    (hs : ∀ u ∈ Set.Ioo a b, 0 ≤ slope x y u) : 0 < theta (2*t) x y := by
  have hd := hasDerivAt_normalized hx hy
  have mono : MonotoneOn (normalized x y) (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Icc]
    exact fun u hu => (hd u).deriv ▸ hs u hu
  have hpos : 0 < normalized x y a := by rw [normalized_eq hx hy ha]; positivity
  have hle := mono (Set.left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  rw [normalized_eq hx hy (ha.trans_le ht.1)] at hle
  exact (mul_pos_iff_of_pos_left (by positivity : 0 < (2:ℝ)^t)).mp (hpos.trans_le hle)

end FivePointEnergy.Tasks.G4.Task_G4_4.ExponentFaces
