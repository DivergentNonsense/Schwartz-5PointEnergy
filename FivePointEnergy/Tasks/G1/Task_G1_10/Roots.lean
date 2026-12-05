module

public import FivePointEnergy.Tasks.G1.Task_G1_10.Diagonal
public import FivePointEnergy.Tasks.G1.Task_G1_9
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The real diagonal and the complex cubic in Tumanov §6.
The non-diagonal elimination is the already merged G1-9 proof. The root
statements below supply exact algebraic data for the subsequent geometry.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate

namespace FivePointEnergy.Tasks.G1.Task_G1_10.Roots

open FivePointEnergy.TaskStatements.G1

/-- The actual G1-9 elimination plus conjugacy gives a common real parameter. -/
theorem real_diagonal (r : ℝ) (hr : r ≠ 0) (x y : ℂ) (hy : y = conj x)
    (hf : eliminationF r x y = 0) (hx : eliminationH r x y = 0)
    (hy' : eliminationH r y x = 0) :
    ∃ a : ℝ, x = (a : ℂ) ∧ y = (a : ℂ) := by
  have heq := Task_G1_9.proof r x y hr hf hx hy'
  have him : x.im = 0 := by
    have h : x.im = -x.im := by simpa using congrArg Complex.im (heq.trans hy)
    linarith
  have hxreal : x = (x.re : ℂ) := by
    apply Complex.ext <;> simp [him]
  exact ⟨x.re, hxreal, heq.symm.trans hxreal⟩

def polynomial (x : ℝ) (z : ℂ) : ℂ := z^3 - (x : ℂ)*z^2 + (x : ℂ)*z - 1

/-- The normalized cubic has a distinguished root at 1. -/
theorem factor (x : ℝ) (z : ℂ) :
    polynomial x z = (z-1)*(z^2+(1-(x : ℂ))*z+1) := by
  simp only [polynomial]
  ring

/-- At the bipyramid branch the three complex roots are exactly 1, i and -i. -/
theorem half_roots (z : ℂ) : polynomial 1 z = 0 ↔ z = 1 ∨ z = Complex.I ∨ z = -Complex.I := by
  have hf : polynomial 1 z = (z-1)*(z-Complex.I)*(z+Complex.I) := by
    calc
      _ = (z-1)*(z^2+1) := by norm_num [polynomial]; ring
      _ = (z-1)*(z-Complex.I)*(z+Complex.I) := by
        rw [mul_assoc]
        congr 1
        calc
          z^2+1 = z^2-Complex.I^2 := by rw [Complex.I_sq]; ring
          _ = (z-Complex.I)*(z+Complex.I) := by ring
  rw [hf]
  simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc]

/-- A unit complex root of the quadratic factor has real part r. -/
theorem quadratic_re (r : ℝ) (z : ℂ) (hz : ‖z‖ = 1)
    (hq : z^2-2*(r : ℂ)*z+1 = 0) : z.re = r := by
  have hn : z * conj z = 1 := by rw [Complex.mul_conj', hz]; norm_num
  have hp : conj z * (z^2-2*(r : ℂ)*z+1) = 0 := by rw [hq, mul_zero]
  have hid : conj z * (z^2-2*(r : ℂ)*z+1) = z+conj z-2*(r : ℂ) := by
    calc
      _ = (z*conj z)*z-2*(r : ℂ)*(z*conj z)+conj z := by ring
      _ = z+conj z-2*(r : ℂ) := by rw [hn]; ring
  rw [hid] at hp
  have hre := congrArg Complex.re hp
  simp at hre
  linarith

/-- The cubic branch has one distinguished root, with every other unit root at real part r. -/
theorem cubic_roots_re (r : ℝ) (z : ℂ) (hz : ‖z‖ = 1)
    (hp : polynomial (2*r+1) z = 0) : z = 1 ∨ z.re = r := by
  have hf : polynomial (2*r+1) z = (z-1)*(z^2-2*(r : ℂ)*z+1) := by
    norm_num [polynomial]
    ring
  rw [hf] at hp
  rcases mul_eq_zero.mp hp with h1 | hq
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (quadratic_re r z hz hq)

end FivePointEnergy.Tasks.G1.Task_G1_10.Roots
