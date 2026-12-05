module

public import FivePointEnergy.Prerequisites.TumanovChecks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Real diagonal elimination for Tumanov §6, equations (29)–(31).
The elimination identities use multiplication throughout, including at zero
values of the intermediate coefficient. The bound on x is the one supplied
by a sum of three unit complex numbers.
-/

@[expose] public section

namespace FivePointEnergy.Tasks.G1.Task_G1_10.Diagonal

def f (r x : ℝ) : ℝ := 3*x^2 + 2*r^2 - x^3 - 2*r^2*x - 4*x - 4*r

def g (r x : ℝ) : ℝ := r*x^2 + (2-2*r)*x + 8*r^3 + 3*r

def a (r : ℝ) : ℝ := 6*r^4 + r^2 + 2*r - 4

def b (r : ℝ) : ℝ := -6*r^4 - 20*r^3 - 3*r^2 - 6*r

def cubic (r : ℝ) : ℝ := 6*r^3 + 3*r + 1

def pyramidEnergy (r : ℝ) : ℝ :=
  4*(r+1)^2 + 4*(r^2+1)^2 + 2*(2*r^2)^2

/-- A linear relation in x obtained directly from the two diagonal equations. -/
theorem linear_identity (r x : ℝ) :
    r^2 * f r x = (-r*x+r+2) * g r x + a r*x + b r := by
  simp only [f, g, a, b]
  ring

/-- The resultant identity retains every factor of the real parameter. -/
theorem resultant_identity (r : ℝ) :
    r*(b r)^2 - (2-2*r)*a r*b r + (8*r^3+3*r)*(a r)^2 =
      2*r^3*(2*r+1)*(2*r^2+2*r+1)*(6*r^2-9*r+8)*cubic r := by
  simp only [a, b, cubic]
  ring

/-- Two real diagonal equations force one of the two nonzero parameter factors. -/
theorem parameter_factor (r x : ℝ) (hr : r ≠ 0) (hf : f r x = 0) (hg : g r x = 0) :
    (2*r+1) * cubic r = 0 := by
  have hb : b r = -a r*x := by
    have h := linear_identity r x
    rw [hf, hg] at h
    linarith
  have hres : 2*r^3*(2*r+1)*(2*r^2+2*r+1)*(6*r^2-9*r+8)*cubic r = 0 := by
    calc
      _ = r*(b r)^2 - (2-2*r)*a r*b r + (8*r^3+3*r)*(a r)^2 :=
        (resultant_identity r).symm
      _ = (a r)^2 * g r x := by rw [hb]; simp only [g]; ring
      _ = 0 := by rw [hg, mul_zero]
  have hq1 : 0 < 2*r^2+2*r+1 := by nlinarith [sq_nonneg (r+1/2)]
  have hq2 : 0 < 6*r^2-9*r+8 := by nlinarith [sq_nonneg (r-3/4)]
  have hn : 2*r^3*(2*r^2+2*r+1)*(6*r^2-9*r+8) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hr))
      (ne_of_gt hq1)) (ne_of_gt hq2)
  have hp : (2*r^3*(2*r^2+2*r+1)*(6*r^2-9*r+8))*((2*r+1)*cubic r) = 0 := by
    calc
      _ = 2*r^3*(2*r+1)*(2*r^2+2*r+1)*(6*r^2-9*r+8)*cubic r := by ring
      _ = 0 := hres
  exact (mul_eq_zero.mp hp).resolve_left hn

private theorem cubic_strictMono : StrictMono cubic := by
  intro r s hrs
  have hq : 0 ≤ r^2+r*s+s^2 := by
    nlinarith [sq_nonneg (r+s), sq_nonneg r, sq_nonneg s]
  have hp := mul_nonneg (sub_nonneg.mpr hrs.le) hq
  dsimp [cubic]
  nlinarith

/-- Exact rational bounds for the unique real cubic root. -/
theorem cubic_bounds (r : ℝ) (hr : cubic r = 0) :
    -(287 : ℝ)/1000 < r ∧ r < -(285 : ℝ)/1000 := by
  constructor
  · by_contra! h
    have hc := cubic_strictMono.monotone h
    rw [hr] at hc
    norm_num [cubic] at hc
  · by_contra! h
    have hc := cubic_strictMono.monotone h
    rw [hr] at hc
    norm_num [cubic] at hc

/-- The radial equation factors along the cubic branch. -/
theorem radial_identity (r x : ℝ) :
    g r x = (x-2*r-1)*(r*x+2-r+2*r^2) + 2*cubic r := by
  simp only [g, cubic]
  ring

/-- The bipyramid parameter forces x = 1, including every real solution of f. -/
theorem half_branch (x : ℝ) (hf : f (-(1 : ℝ)/2) x = 0) : x = 1 := by
  have hp : (x-1)*(2*x^2-4*x+5) = 0 := by
    dsimp [f] at hf
    nlinarith only [hf]
  have hq : 0 < 2*x^2-4*x+5 := by nlinarith [sq_nonneg (x-1)]
  have hx := (mul_eq_zero.mp hp).resolve_right (ne_of_gt hq)
  linarith

/-- On the cubic branch, the bound from three unit points fixes the remaining real parameter. -/
theorem cubic_branch (r x : ℝ) (hr : cubic r = 0) (hx : x ∈ Set.Icc (-3 : ℝ) 3)
    (hg : g r x = 0) : x = 2*r+1 := by
  have hrneg : r < 0 := (cubic_bounds r hr).2.trans (by norm_num)
  have hmul := mul_le_mul_of_nonpos_left hx.2 hrneg.le
  have hq : 0 < r*x+2-r+2*r^2 := by
    nlinarith [sq_nonneg (r+1/2)]
  have hp : (x-2*r-1)*(r*x+2-r+2*r^2) = 0 := by
    have h := radial_identity r x
    rw [hg, hr] at h
    linarith
  have hx' := (mul_eq_zero.mp hp).resolve_right (ne_of_gt hq)
  linarith

/-- Classification of the real diagonal system in the nonzero-r branch. -/
theorem classify (r x : ℝ) (hr : r ≠ 0) (hx : x ∈ Set.Icc (-3 : ℝ) 3)
    (hf : f r x = 0) (hg : g r x = 0) :
    (r = -(1 : ℝ)/2 ∧ x = 1) ∨ (cubic r = 0 ∧ x = 2*r+1) := by
  rcases mul_eq_zero.mp (parameter_factor r x hr hf hg) with hhalf | hcubic
  · have heq : r = -(1 : ℝ)/2 := by linarith
    exact Or.inl ⟨heq, half_branch x (by simpa only [heq] using hf)⟩
  · exact Or.inr ⟨hcubic, cubic_branch r x hcubic hx hg⟩

/-- The zero parameter gives x = 0 whenever the diagonal radial equation holds. -/
theorem zero_branch (x : ℝ) (hg : g 0 x = 0) : x = 0 := by
  norm_num [g] at hg
  linarith

/-- The cubic branch has strictly greater inner-product energy than the TBP. -/
theorem cubic_energy_gt (r : ℝ) (hr : cubic r = 0) : (27 : ℝ)/4 < pyramidEnergy r :=
  tumanovPyramidEnergy_gt r hr

end FivePointEnergy.Tasks.G1.Task_G1_10.Diagonal
