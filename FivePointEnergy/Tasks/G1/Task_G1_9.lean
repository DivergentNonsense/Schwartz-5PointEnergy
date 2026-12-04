module

public import FivePointEnergy.TaskStatements.G1
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G1-9: Tumanov off-diagonal elimination (Tumanov v2 §6, (25), (27)–(28))

Delivery for `FivePointEnergy.Tasks.G1.Task_G1_9.proof`, target path
`FivePointEnergy/Tasks/G1/Task_G1_9.lean`.

For real `r ≠ 0` and complex `x, y`, the three cleared stationary equations of Tumanov §6,
`f₀ = B_xB_y − D_xD_y = 0`, `h₀ = 0` and `h̃₀ = h₀(y, x, r) = 0` (the task statement's
`eliminationF r x y`, `eliminationH r x y`, `eliminationH r y x`), force `x = y`.
The task depends on no other task.

## Method (执行说明 G1-9)

Assume `x ≠ y` and put `u = x + y`, `v = xy`.

1. `h₀ − h̃₀ = (x − y)(6v − 12r² + (18r³ + 9r)u)`, hence `v = 2r² − 3/2·r(2r² + 1)u`.
2. `f₀` and `h₀ + h̃₀` are symmetric, hence polynomials in `u, v` (`Fuv`, `Huv`). After the
   substitution they read `r·F(u)` and `r²·H(u)` for the cubic `F` and the quadratic `H` below,
   so `F(u) = H(u) = 0` because `r ≠ 0`.
3. Pseudo-remainder identity `h₂²F = (h₂f₃u + h₂f₂ − f₃h₁)H + r²P(Lu − 4rM)`, where `f₂` is the
   (signed) coefficient of `u²`. Since `r²P ≠ 0`, `Lu = 4rM`.
4. `L²H = 0` expands to `h₂(Lu)² + h₁(Lu)L + h_cL² = 0`; the final identity evaluates the left
   side at `Lu = 4rM` as `4r(3r² + 1)(12r⁴ + 22r² + 11)P·[bracket]`. For real `r ≠ 0` this is a
   product of nonzero numbers (`4r ≠ 0`, the other real factors are strictly positive), so it
   cannot vanish. Contradiction, hence `x = y`.

All polynomial identities are proved by `ring` over `ℂ` with `r` embedded through `(r : ℂ)`;
positivity is proved in `ℝ` and transported with `Complex.ofReal_eq_zero`.
-/

@[expose] public section

noncomputable section

namespace FivePointEnergy.Tasks.G1.Task_G1_9

open FivePointEnergy.TaskStatements.G1 (eliminationB eliminationD eliminationF eliminationH)

/-! ### The polynomials -/

/-- `P = 36r⁴ + 36r² + 17` as a complex polynomial in `r`. -/
def Pc (r : ℝ) : ℂ := 36 * (r : ℂ) ^ 4 + 36 * (r : ℂ) ^ 2 + 17

/-- `f₀ = B_xB_y − D_xD_y` as a polynomial in `u = x + y`, `v = xy`. -/
def Fuv (r : ℝ) (u v : ℂ) : ℂ :=
  4 * (r : ℂ) ^ 4 - 16 * (r : ℂ) ^ 2 - 8 * (r : ℂ) ^ 3 * u - 16 * (r : ℂ) * u
    - 2 * (r : ℂ) ^ 2 * u ^ 2 - 2 * (r : ℂ) ^ 2 * u ^ 2 * v + 4 * (r : ℂ) ^ 2 * v ^ 2
    + 4 * (r : ℂ) ^ 2 * v - 4 * (r : ℂ) ^ 4 * v - 4 * (r : ℂ) * u * v - v ^ 3 + v ^ 2 - 16 * v

/-- `h₀(x, y) + h₀(y, x)` as a polynomial in `u`, `v`. -/
def Huv (r : ℝ) (u v : ℂ) : ℂ :=
  32 * (r : ℂ) ^ 5 + 22 * (r : ℂ) ^ 3 * u ^ 2 - 44 * (r : ℂ) ^ 3 * v + 12 * (r : ℂ) ^ 3
    - 4 * (r : ℂ) ^ 2 * u + 9 * (r : ℂ) * u ^ 2 + 2 * (r : ℂ) * v ^ 2 - 34 * (r : ℂ) * v + 6 * u * v

/-- The linear relation `v = 2r² − 3/2·r(2r² + 1)u` obtained in step 1. -/
def vsub (r : ℝ) (u : ℂ) : ℂ := 2 * (r : ℂ) ^ 2 - (3 / 2 : ℂ) * (r : ℂ) * (2 * (r : ℂ) ^ 2 + 1) * u

/-- The cubic coefficient `f₃` of `F`. -/
def f3 (r : ℝ) : ℂ := (3 / 8 : ℂ) * (r : ℂ) ^ 2 * (2 * (r : ℂ) ^ 2 + 1) * Pc r

/-- The quadratic coefficient `f₂` of `F` (signed, i.e. the coefficient of `u²`). -/
def f2 (r : ℝ) : ℂ := -(1 / 4 : ℂ) * (r : ℂ) * (2 * (r : ℂ) ^ 2 + 1) * (6 * (r : ℂ) ^ 2 - 5) * (6 * (r : ℂ) ^ 2 + 5)

/-- The linear coefficient `f₁` of `F`. -/
def f1 (r : ℝ) : ℂ := -4 * (6 * (r : ℂ) ^ 4 - 5 * (r : ℂ) ^ 2 - 2)

/-- The constant coefficient `f_c` of `F`. -/
def fc (r : ℝ) : ℂ := 16 * (r : ℂ) * ((r : ℂ) ^ 2 - 3)

/-- The cubic `F` of step 2. -/
def Fc (r : ℝ) (u : ℂ) : ℂ := f3 r * u ^ 3 + f2 r * u ^ 2 + f1 r * u + fc r

/-- The quadratic coefficient `h₂ = rP/2` of `H`. -/
def h2 (r : ℝ) : ℂ := (1 / 2 : ℂ) * (r : ℂ) * Pc r

/-- The linear coefficient `h₁` of `H`. -/
def h1 (r : ℝ) : ℂ := 108 * (r : ℂ) ^ 4 + 156 * (r : ℂ) ^ 2 + 59

/-- The constant coefficient `h_c` of `H`. -/
def hc (r : ℝ) : ℂ := -8 * (r : ℂ) * (6 * (r : ℂ) ^ 2 + 7)

/-- The quadratic `H` of step 2. -/
def Hc (r : ℝ) (u : ℂ) : ℂ := h2 r * u ^ 2 + h1 r * u + hc r

/-- The multiplier `L`. -/
def Lc (r : ℝ) : ℂ :=
  10368 * (r : ℂ) ^ 10 + 33048 * (r : ℂ) ^ 8 + 42732 * (r : ℂ) ^ 6 + 27702 * (r : ℂ) ^ 4
    + 8993 * (r : ℂ) ^ 2 + 1155

/-- The multiplier `M`. -/
def Mc (r : ℝ) : ℂ :=
  1080 * (r : ℂ) ^ 8 + 3168 * (r : ℂ) ^ 6 + 3498 * (r : ℂ) ^ 4 + 1670 * (r : ℂ) ^ 2 + 317

/-- The bracket of the final identity, as a complex polynomial in `r`. -/
def bracketC (r : ℝ) : ℂ :=
  (r : ℂ) ^ 8 * (2592 * ((r : ℂ) ^ 2 - 2) ^ 2 + 32256) + 142416 * (r : ℂ) ^ 6
    + 159482 * (r : ℂ) ^ 4 + 79500 * (r : ℂ) ^ 2 + 15645

/-- The right-hand side of the final identity. -/
def Rc (r : ℝ) : ℂ :=
  4 * (r : ℂ) * (3 * (r : ℂ) ^ 2 + 1) * (12 * (r : ℂ) ^ 4 + 22 * (r : ℂ) ^ 2 + 11) * Pc r * bracketC r

/-- The real factor `P = 36r⁴ + 36r² + 17`. -/
def Pr (r : ℝ) : ℝ := 36 * r ^ 4 + 36 * r ^ 2 + 17

/-- The real bracket of the final identity. -/
def bracket (r : ℝ) : ℝ :=
  r ^ 8 * (2592 * (r ^ 2 - 2) ^ 2 + 32256) + 142416 * r ^ 6 + 159482 * r ^ 4 + 79500 * r ^ 2 + 15645

/-! ### Step 1: subtracting the two `h₀` equations -/

/-- `h₀(x, y) − h₀(y, x) = (x − y)(6v − 12r² + (18r³ + 9r)u)` with `u = x + y`, `v = xy`. -/
theorem h_sub (r : ℝ) (x y : ℂ) :
    eliminationH r x y - eliminationH r y x =
      (x - y) * (6 * (x * y) - 12 * (r : ℂ) ^ 2 + (18 * (r : ℂ) ^ 3 + 9 * (r : ℂ)) * (x + y)) := by
  unfold eliminationH eliminationB eliminationD
  ring

/-- The linear relation `v = vsub r u` extracted from step 1. -/
theorem vsub_eq (r : ℝ) (u v : ℂ)
    (hv : 6 * v - 12 * (r : ℂ) ^ 2 + (18 * (r : ℂ) ^ 3 + 9 * (r : ℂ)) * u = 0) : v = vsub r u := by
  unfold vsub
  linear_combination (1 / 6 : ℂ) * hv

/-! ### Step 2: symmetric polynomials in `u = x + y`, `v = xy` -/

/-- `f₀` as a polynomial in `u`, `v`. -/
theorem F_uv (r : ℝ) (x y : ℂ) : eliminationF r x y = Fuv r (x + y) (x * y) := by
  unfold eliminationF eliminationB eliminationD Fuv
  ring

/-- `h₀(x, y) + h₀(y, x)` as a polynomial in `u`, `v`. -/
theorem H_uv (r : ℝ) (x y : ℂ) :
    eliminationH r x y + eliminationH r y x = Huv r (x + y) (x * y) := by
  unfold eliminationH eliminationB eliminationD Huv
  ring

/-- After the substitution of step 1, `f₀` becomes `r · F(u)`. -/
theorem Fuv_vsub (r : ℝ) (u : ℂ) : Fuv r u (vsub r u) = (r : ℂ) * Fc r u := by
  unfold Fuv vsub Fc f3 f2 f1 fc Pc
  ring

/-- After the substitution of step 1, `h₀ + h̃₀` becomes `r² · H(u)`. -/
theorem Huv_vsub (r : ℝ) (u : ℂ) : Huv r u (vsub r u) = (r : ℂ) ^ 2 * Hc r u := by
  unfold Huv vsub Hc h2 h1 hc Pc
  ring

/-! ### Step 3: the pseudo-remainder identity -/

/-- `h₂²F = (h₂f₃u + h₂f₂ − f₃h₁)H + r²P(Lu − 4rM)`. -/
theorem pseudo_remainder (r : ℝ) (u : ℂ) :
    h2 r ^ 2 * Fc r u =
      (h2 r * f3 r * u + h2 r * f2 r - f3 r * h1 r) * Hc r u +
        (r : ℂ) ^ 2 * Pc r * (Lc r * u - 4 * (r : ℂ) * Mc r) := by
  unfold Fc Hc f3 f2 f1 fc h2 h1 hc Pc Lc Mc
  ring

/-! ### Step 4: the final identity -/

/-- `L²H = h₂(Lu)² + h₁(Lu)L + h_cL²`. -/
theorem L2H (r : ℝ) (u : ℂ) :
    Lc r ^ 2 * Hc r u = h2 r * (Lc r * u) ^ 2 + h1 r * (Lc r * u) * Lc r + hc r * Lc r ^ 2 := by
  unfold Hc
  ring

/-- The final identity: the left side of `L2H` at `Lu = 4rM` equals `Rc r`, a nonzero number. -/
theorem final_identity (r : ℝ) :
    h2 r * (4 * (r : ℂ) * Mc r) ^ 2 + h1 r * (4 * (r : ℂ) * Mc r) * Lc r + hc r * Lc r ^ 2 = Rc r := by
  unfold h2 h1 hc Mc Lc Rc Pc bracketC
  ring

/-! ### Positivity of the real factors -/

/-- A positive real number is nonzero in `ℂ`. -/
theorem ofReal_ne_zero_of_pos {a : ℝ} (h : 0 < a) : (a : ℂ) ≠ 0 :=
  fun hc => h.ne' (Complex.ofReal_eq_zero.mp hc)

/-- `3r² + 1 > 0`. -/
theorem three_sq_pos (r : ℝ) : 0 < 3 * r ^ 2 + 1 := by
  positivity

/-- `12r⁴ + 22r² + 11 > 0`. -/
theorem twelve_sq_pos (r : ℝ) : 0 < 12 * r ^ 4 + 22 * r ^ 2 + 11 := by
  positivity

/-- `P = 36r⁴ + 36r² + 17 > 0`. -/
theorem Pr_pos (r : ℝ) : 0 < Pr r := by
  unfold Pr
  positivity

/-- The bracket is positive: `r⁸(2592(r² − 2)² + 32256) ≥ 0` and the remaining terms are
nonnegative with constant `15645 > 0`. -/
theorem bracket_pos (r : ℝ) : 0 < bracket r := by
  unfold bracket
  positivity

/-- Real-to-complex transport of the factors of `Rc`. -/
theorem Pc_cast (r : ℝ) : (Pr r : ℂ) = Pc r := by
  unfold Pr Pc
  norm_cast

theorem bracket_cast (r : ℝ) : (bracket r : ℂ) = bracketC r := by
  unfold bracket bracketC
  norm_cast

theorem three_cast (r : ℝ) : ((3 * r ^ 2 + 1 : ℝ) : ℂ) = 3 * (r : ℂ) ^ 2 + 1 := by
  norm_cast

theorem twelve_cast (r : ℝ) :
    ((12 * r ^ 4 + 22 * r ^ 2 + 11 : ℝ) : ℂ) = 12 * (r : ℂ) ^ 4 + 22 * (r : ℂ) ^ 2 + 11 := by
  norm_cast

/-- The right-hand side of the final identity does not vanish for real `r ≠ 0`. -/
theorem Rc_ne_zero (r : ℝ) (hr : r ≠ 0) : Rc r ≠ 0 := by
  have hR : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have h4 : (4 : ℂ) * (r : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hR
  have h3 : 3 * (r : ℂ) ^ 2 + 1 ≠ 0 := by
    rw [← three_cast r]
    exact ofReal_ne_zero_of_pos (three_sq_pos r)
  have h12 : 12 * (r : ℂ) ^ 4 + 22 * (r : ℂ) ^ 2 + 11 ≠ 0 := by
    rw [← twelve_cast r]
    exact ofReal_ne_zero_of_pos (twelve_sq_pos r)
  have hP : Pc r ≠ 0 := by
    rw [← Pc_cast r]
    exact ofReal_ne_zero_of_pos (Pr_pos r)
  have hK : bracketC r ≠ 0 := by
    rw [← bracket_cast r]
    exact ofReal_ne_zero_of_pos (bracket_pos r)
  unfold Rc
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h4 h3) h12) hP) hK

/-! ### The theorem -/

theorem proof : FivePointEnergy.TaskStatements.G1.G1_9 := by
  unfold FivePointEnergy.TaskStatements.G1.G1_9
  intro r x y hr hF hH hHt
  by_contra hxy
  have hR : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  -- Step 1: `v = vsub r u`.
  have hsub : (x - y) * (6 * (x * y) - 12 * (r : ℂ) ^ 2 + (18 * (r : ℂ) ^ 3 + 9 * (r : ℂ)) * (x + y)) = 0 := by
    rw [← h_sub r x y, hH, hHt]
    ring
  have hv : 6 * (x * y) - 12 * (r : ℂ) ^ 2 + (18 * (r : ℂ) ^ 3 + 9 * (r : ℂ)) * (x + y) = 0 :=
    (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hxy)
  have hvsub : x * y = vsub r (x + y) := vsub_eq r (x + y) (x * y) hv
  -- Step 2: `F(u) = 0` and `H(u) = 0`.
  have hFu : Fc r (x + y) = 0 := by
    have h := F_uv r x y
    rw [hF, hvsub, Fuv_vsub] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hR
  have hHu : Hc r (x + y) = 0 := by
    have h := H_uv r x y
    rw [hH, hHt, add_zero, hvsub, Huv_vsub] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 2 hR)
  -- Step 3: `L u = 4 r M`.
  have hP : Pc r ≠ 0 := by
    rw [← Pc_cast r]
    exact ofReal_ne_zero_of_pos (Pr_pos r)
  have hL : Lc r * (x + y) = 4 * (r : ℂ) * Mc r := by
    have h := pseudo_remainder r (x + y)
    rw [hFu, hHu] at h
    simp only [mul_zero, zero_add] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero (pow_ne_zero 2 hR) hP))
  -- Step 4: `L² H(u) = 0` contradicts the final identity.
  have hL2 : h2 r * (Lc r * (x + y)) ^ 2 + h1 r * (Lc r * (x + y)) * Lc r + hc r * Lc r ^ 2 = 0 := by
    rw [← L2H r (x + y), hHu, mul_zero]
  rw [hL, final_identity r] at hL2
  exact Rc_ne_zero r hr hL2

end FivePointEnergy.Tasks.G1.Task_G1_9

-- Local axiom audit (the project's `verify_task.py` repeats this on the delivered module).
#print axioms FivePointEnergy.Tasks.G1.Task_G1_9.proof
