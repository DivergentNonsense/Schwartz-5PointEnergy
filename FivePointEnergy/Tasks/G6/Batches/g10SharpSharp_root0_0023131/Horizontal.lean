module

public import FivePointEnergy.Tasks.G6.Batches.g10SharpSharp_root0_0023131.TwoVariables
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! The horizontal correction for both signs of each lateral coordinate. -/

public section

namespace FivePointEnergy.Tasks.G6.Batches.g10SharpSharp_root0_0023131

private theorem loss {x y z a b c : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b)
    (hz : |z| ≤ c) : -(a*b*c) ≤ x*y*z := by
  have ha := (abs_nonneg x).trans hx
  have hb := (abs_nonneg y).trans hy
  apply (neg_le_neg _).trans (neg_abs_le _)
  rw [abs_mul, abs_mul]
  gcongr

/-- The same two-height model applies throughout the competition region. The two sums
of transverse horizontal coordinates enter only through their absolute bounds. -/
theorem horizontal_budget {A C u w v r s p q d e α I J : ℝ}
    (hA : 19 / 10 ≤ A) (hC : 9 / 5 ≤ C)
    (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1 / 8)
    (hr : |r| ≤ 1 / 8) (hs : |s| ≤ 1 / 8) (hwsmall : |w| ≤ 1/10)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 5 / 12) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 3 / 4)
    (hd₀ : 0 ≤ d) (_hd₁ : d ≤ 1 / 4) (_he₀ : -(3 / 8) ≤ e)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 28000)
    (hu : u * A = p * d + v ^ 2) (hw : w * C = q * e + r * s)
    (hI : I = A * r + v * w + d * q) (hJ : J = u * s + v * C - p * e) :
    α * (u * r - v * w) ≤ 4000 * d ^ 2 + 1800 * e ^ 2 + 10000 * (I ^ 2 + J ^ 2) := by
  have ha : 0 < A := by linarith only [hA]
  have hc : 0 < C := by linarith only [hC]
  have ua : 0 ≤ u := by apply nonneg_of_mul_nonneg_left _ ha; rw [hu]; positivity
  have ub : u ≤ d/4 + v/14 := by
    apply le_of_mul_le_mul_right _ ha
    nlinarith only [hu,mul_nonneg hd₀ (show 0 ≤ A/4-p by linarith only [hA, hp₁]),
      mul_nonneg hv₀ (show 0 ≤ A/14-v by linarith only [hA,hv₁])]
  let a := α/A
  let c := α/C
  have a₀ : 0 ≤ a := div_nonneg hα₀ ha.le
  have c₀ : 0 ≤ c := div_nonneg hα₀ hc.le
  have a₁ : a ≤ 15000 := (div_le_iff₀ ha).mpr (by linarith only [hα₁,hA])
  have c₁ : c ≤ 16000 := (div_le_iff₀ hc).mpr (by linarith only [hα₁,hC])
  have aA : a*A = α := div_mul_cancel₀ _ ha.ne'
  have cC : c*C = α := div_mul_cancel₀ _ hc.ne'
  have aU := congrArg (fun z : ℝ => a*z) hu
  have cW := congrArg (fun z : ℝ => c*z) hw
  have au : α*u = a*(p*d+v^2) := by calc
    _ = a*(u*A) := by rw [← aA]; ring
    _ = _ := aU
  have cw : α*w = c*(q*e+r*s) := by calc
    _ = c*(w*C) := by rw [← cC]; ring
    _ = _ := cW
  have k₁ : |20000*q-a*p| ≤ 15000 := by
    rw [abs_le]
    constructor <;> nlinarith only [mul_nonneg a₀ hp₀,
      mul_le_mul a₁ hp₁ hp₀ (by norm_num : (0:ℝ) ≤ 15000),hq₀,hq₁]
  have k₂ : |c*q-20000*p| ≤ 12000 := by
    rw [abs_le]
    constructor <;> nlinarith only [mul_nonneg c₀ hq₀,
      mul_le_mul c₁ hq₁ hq₀ (by norm_num : (0:ℝ) ≤ 16000),hp₀,hp₁]
  have term₁ := loss k₁ (abs_of_nonneg hd₀).le (le_refl |r|)
  have term₂ := loss k₂ (abs_of_nonneg hv₀).le (le_refl |e|)
  have term₃ := loss (le_refl |r|) (abs_of_nonneg hv₀).le hwsmall
  have term₄ := loss (abs_of_nonneg hv₀).le ((abs_of_nonneg ua).le.trans ub) hs
  have v₂ : 0 ≤ v^2 := sq_nonneg _
  have term₅ := loss (show |-a| ≤ 15000 by rwa [abs_neg,abs_of_nonneg a₀]) (abs_of_nonneg v₂).le hr
  have term₆ := loss (show |c| ≤ 16000 by rwa [abs_of_nonneg c₀]) (abs_of_nonneg hv₀).le
    (show |r*s| ≤ |r| * (1/8) by rw [abs_mul]; gcongr)
  have ident : 20000*(r*I + v*J) - α*(u*r-v*w) =
      20000*A*r^2 + 20000*C*v^2 + (20000*q-a*p)*d*r + (c*q-20000*p)*v*e +
      20000*(r*v*w) + 20000*(v*u*s) + -a*v^2*r + c*v*(r*s) := by
    rw [hI,hJ,mul_sub α (u*r) (v*w), ← mul_assoc α u,au,show α*(v*w)=v*(α*w) by ring,cw]
    ring
  have main : 38000*r^2 + 36000*v^2 ≤ 20000*A*r^2 + 20000*C*v^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hA) (sq_nonneg r),
      mul_nonneg (sub_nonneg.mpr hC) (sq_nonneg v)]
  have remainder : α*(u*r-v*w) ≤ 20000*(r*I+v*J)-38000*r^2-36000*v^2+
      15000*d * |r|+12000*v * |e|+4000 * |r| * v+625*d*v+2055*v^2 := by
    linarith only [ident,main,term₁,term₂,term₃,term₄,term₅,term₆,v₂]
  nlinarith only [remainder, sq_nonneg (I-r),sq_nonneg (J-v),
    sq_nonneg (d-2 * |r|), sq_nonneg (d-(5/4)*v),sq_nonneg (|e|-(10/3)*v),
    sq_nonneg (|r|-v), sq_abs r,sq_abs e,sq_nonneg r,v₂]

end FivePointEnergy.Tasks.G6.Batches.g10SharpSharp_root0_0023131
