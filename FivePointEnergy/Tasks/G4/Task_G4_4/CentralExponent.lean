module

public import FivePointEnergy.Tasks.G4.Task_G4_4.ExponentFaces
public import FivePointEnergy.TaskStatements.Numerics.G4
import FivePointEnergy.Shared.PowerLogBounds
import FivePointEnergy.Tasks.G4.Task_G4_5_Core
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Four exponent strips suffice for the entire closed critical square below exponent fifteen. -/

@[expose] public section

noncomputable section

namespace FivePointEnergy.Tasks.G4.Task_G4_4.CentralExponent

open FivePointEnergy.TaskStatements.G4
open FivePointEnergy.TaskStatements.Numerics.G4 (Exponent15)
open ExponentFaces

private def kind : Fin 7 → Fin 5 := ![0, 1, 1, 2, 2, 3, 4]

/-- All four strips share these five enclosures (cross, pole, opposite, 2/3, 1/2). -/
private def bases : Fin 5 → ℚ × ℚ := ![(1, 20463/20000), (43463/50000, 44141/50000),
  (3181/6250, 25579/50000), (33333/50000, 66667/100000), (1/2, 1/2)]

/-- Logarithms and powers use integer endpoints in units of 1/10000. -/
private def logs : Fin 5 → ℚ × ℚ :=
  ![(0,229), (-1402,-1246), (-6754,-6702), (-4055,-4054), (-6932,-6931)]

private def powers : Fin 4 → Fin 5 → ℚ × ℚ := ![
  ![(10000,11671), (3883,4449), (104,129), (647,717), (92,111)],
  ![(10000,11738), (3750,4312), (88,109), (585,648), (78,93)],
  ![(10000,11805), (3621,4180), (74,92), (528,586), (65,79)],
  ![(10000,11873), (3496,4052), (63,78), (477,529), (55,66)]]

private theorem cross_bounds {x y : ℝ} (hx : x ∈ criticalInterval) (hy : y ∈ criticalInterval) :
    2 * crossBase x y ∈ Set.Icc 1 (20463/20000 : ℝ) := by
  have bounds {v : ℝ} (hv : v ∈ criticalInterval) : (55/64 : ℝ)^2 ≤ v^2 ∧ v^2 ≤ 1 := by
    constructor
    · exact pow_le_pow_left₀ (by norm_num) hv.1 2
    · have h := pow_le_pow_left₀ (by linarith [hv.1] : 0 ≤ v) (le_trans hv.2 (by norm_num : (56/64 : ℝ) ≤ 1)) 2
      simpa using h
  obtain ⟨xl, xu⟩ := bounds hx
  obtain ⟨yl, yu⟩ := bounds hy
  have hi := mul_le_mul (show 1-x^2 ≤ 1-(55/64:ℝ)^2 by linarith)
    (show 1-y^2 ≤ 1-(55/64:ℝ)^2 by linarith) (sub_nonneg.mpr yu) (by norm_num)
  have lo := mul_nonneg (sub_nonneg.mpr xu) (sub_nonneg.mpr yu)
  have hd : 0 < 4*(x^2+y^2) := by nlinarith
  unfold crossBase
  rw [← mul_div_assoc]
  exact ⟨(le_div_iff₀ hd).mpr (by nlinarith only [lo]),
    (div_le_iff₀ hd).mpr (by nlinarith only [hi, xl, yl])⟩

private theorem pole_bounds {x : ℝ} (hx : x ∈ criticalInterval) :
    2 * poleBase x ∈ Set.Icc (43463/50000 : ℝ) (44141/50000 : ℝ) := by
  have lo := Task_G4_5.poleBase_mono (by norm_num : (0:ℝ) < 55/64) hx.1
  have hi := Task_G4_5.poleBase_mono (by linarith [hx.1] : 0 < x) hx.2
  norm_num [poleBase] at lo hi ⊢
  constructor <;> linarith

private theorem opposite_bounds {x : ℝ} (hx : x ∈ criticalInterval) :
    2 * oppositeBase x ∈ Set.Icc (3181/6250 : ℝ) (25579/50000 : ℝ) := by
  have lo := Task_G4_5.oppositeBase_antitone (by linarith [hx.1] : 0 < x) hx.2 (by norm_num)
  have hi := Task_G4_5.oppositeBase_antitone (by norm_num : (0:ℝ) < 55/64) hx.1
    (hx.2.trans (by norm_num : (56/64 : ℝ) ≤ 1))
  norm_num [oppositeBase] at lo hi ⊢
  constructor <;> linarith

private theorem base_mem {x y : ℝ} (hx : x ∈ criticalInterval) (hy : y ∈ criticalInterval)
    (k : Fin 7) : base x y k ∈ Set.Icc ((bases (kind k)).1 : ℝ) ((bases (kind k)).2 : ℝ) := by
  fin_cases k <;> norm_num [base, kind, bases] <;>
    first | exact cross_bounds hx hy | exact pole_bounds hx | exact pole_bounds hy
          | exact opposite_bounds hx | exact opposite_bounds hy

private theorem powers_checked (i : Fin 4) (k : Fin 5) :
    rpowRectangleCheck (bases k).1 (bases k).2 (26+i.val) 4 (27+i.val) 4
      ((powers i k).1/10000) ((powers i k).2/10000) = true := by
  fin_cases i <;> fin_cases k <;> decide +kernel

private theorem logs_checked (k : Fin 5) :
    logRectangleCheck (bases k).1 (bases k).2 8 ((logs k).1/10000) ((logs k).2/10000) = true := by
  fin_cases k <;> decide +kernel

private def low (i : Fin 4) (k : Fin 5) :=
  min ((powers i k).1/10000 * ((logs k).1/10000)) ((powers i k).2/10000 * ((logs k).1/10000))

private def high (i : Fin 4) (k : Fin 5) :=
  max ((powers i k).1/10000 * ((logs k).2/10000)) ((powers i k).2/10000 * ((logs k).2/10000))

private theorem strip_sum (i : Fin 4) :
    4 * high i 0 + 4 * high i 1 + 2 * high i 2 - 3 * low i 3 - low i 4 < 0 := by
  fin_cases i <;> decide +kernel

private theorem product_mem {p z l h a b : ℝ} (hp : 0 ≤ p)
    (hpI : p ∈ Set.Icc l h) (hzI : z ∈ Set.Icc a b) :
    p*z ∈ Set.Icc (min (l*a) (h*a)) (max (l*b) (h*b)) := by
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left hzI.1 hp)
    rcases le_total 0 a with ha | ha
    · exact (min_le_left ..).trans (mul_le_mul_of_nonneg_right hpI.1 ha)
    · exact (min_le_right ..).trans (mul_le_mul_of_nonpos_right hpI.2 ha)
  · apply le_trans (mul_le_mul_of_nonneg_left hzI.2 hp)
    rcases le_total 0 b with hb | hb
    · exact (mul_le_mul_of_nonneg_right hpI.2 hb).trans (le_max_right ..)
    · exact (mul_le_mul_of_nonpos_right hpI.1 hb).trans (le_max_left ..)

private theorem strip_slope {x y t : ℝ} (hx : x ∈ criticalInterval) (hy : y ∈ criticalInterval)
    (i : Fin 4) (ht : t ∈ Set.Icc ((26+(i.val:ℝ))/4) ((27+(i.val:ℝ))/4)) :
    slope x y t < 0 := by
  have term (k : Fin 7) : base x y k ^ t * Real.log (base x y k) ∈
      Set.Icc (low i (kind k) : ℝ) (high i (kind k) : ℝ) := by
    have hb := base_mem hx hy k
    have hpow := rpowRectangleCheck_sound (powers_checked i (kind k)) hb (by simpa using ht)
    have hlog := logRectangleCheck_sound (logs_checked (kind k)) hb
    have hp : 0 < base x y k := by
      have pos : (0:ℚ) < (bases (kind k)).1 := by
        generalize kind k = j
        fin_cases j <;> decide +kernel
      exact (Rat.cast_pos.mpr pos).trans_le hb.1
    simpa [low, high] using product_mem (Real.rpow_pos_of_pos hp t).le hpow hlog
  have hs : 4 * (high i 0 : ℝ) + 4 * (high i 1 : ℝ) + 2 * (high i 2 : ℝ) -
      3 * (low i 3 : ℝ) - (low i 4 : ℝ) < 0 := by exact_mod_cast strip_sum i
  simp only [ExponentFaces.slope, Fin.sum_univ_succ]
  simp [weight]
  have h₀ := (term 0).2
  have h₁ := (term 1).2
  have h₂ := (term 2).2
  have h₃ := (term 3).2
  have h₄ := (term 4).2
  have h₅ := (term 5).1
  have h₆ := (term 6).1
  norm_num [kind] at h₀ h₁ h₂ h₃ h₄ h₅ h₆
  linarith only [hs, h₀, h₁, h₂, h₃, h₄, h₅, h₆]

/-- Reuse the accepted exponent-15 face at every point of the closed critical square. -/
theorem positive (endpoint : Exponent15) {s x y : ℝ} (hs : s ∈ Set.Icc 13 15)
    (hx : x ∈ criticalInterval) (hy : y ∈ criticalInterval) : 0 < theta s x y := by
  have broad {v : ℝ} (hv : v ∈ criticalInterval) : v ∈ broadInterval :=
    ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have H := positive_of_upper (Task_G4_1.broadInterval_pos (broad hx))
    (Task_G4_1.broadInterval_pos (broad hy)) (a := (13/2:ℝ)) (b := (15/2:ℝ)) (t := s/2)
    (by norm_num) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    (by convert endpoint x (broad hx) y (broad hy) using 1; norm_num)
  have sign (u : ℝ) (hu : u ∈ Set.Ioo (13/2:ℝ) (15/2:ℝ)) : slope x y u ≤ 0 := by
    by_cases h0 : u ≤ 27/4
    · apply (strip_slope hx hy (0 : Fin 4) ?_).le
      norm_num; exact ⟨hu.1.le, h0⟩
    by_cases h1 : u ≤ 28/4
    · apply (strip_slope hx hy (1 : Fin 4) ?_).le
      norm_num at *; constructor <;> linarith
    by_cases h2 : u ≤ 29/4
    · apply (strip_slope hx hy (2 : Fin 4) ?_).le
      norm_num at *; constructor <;> linarith
    apply (strip_slope hx hy (3 : Fin 4) ?_).le
    norm_num at *; constructor <;> linarith [hu.2]
  convert H sign using 1; ring_nf

end FivePointEnergy.Tasks.G4.Task_G4_4.CentralExponent
