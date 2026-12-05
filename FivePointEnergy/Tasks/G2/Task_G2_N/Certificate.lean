module

public import FivePointEnergy.Tasks.G2.Task_G2_N.Terms
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # G2-N: the centre certificate of the cubic local energy

Kernel checks of the integer evaluation `cubicVal` (`Terms.lean`) at the centre `ξ₀`, for the
local energy `E` of `G₃`. Values are scaled by `K = 4^16 · 3^14` and read as `A + B √3`.

* `stationary_check`: the seven first partials vanish.
* `hessian_check`: the Hessian is `(hessA + hessB √3) / 4` entrywise.
* `third_check`, `fourth_check`: on every non-decreasing word of length three and four,
  `|A| + 2 |B| ≤ 400 K` and `≤ 4000 K`. The largest values are `364.5` and `3645`.
-/

@[expose] public section

namespace FivePointEnergy.Tasks.G2.Task_G2_N

/-- `K / 4`. -/
def K4 : ℤ := 4 ^ 15 * 3 ^ 14

/-- Four times the rational part of the centre Hessian. -/
def hessA : Fin 7 → Fin 7 → ℤ :=
  ![![288, -144, 0, 0, 0, -144, 0], ![-144, 918, 0, -144, 0, 54, 0],
    ![0, 0, 378, 0, 72, 0, -189], ![0, -144, 0, 288, 0, -144, 0], ![0, 0, 72, 0, 288, 0, 72],
    ![-144, 54, 0, -144, 0, 918, 0], ![0, 0, -189, 0, 72, 0, 378]]

/-- Four times the `√3` part of the centre Hessian. -/
def hessB : Fin 7 → Fin 7 → ℤ :=
  ![![0, 0, -72, 0, 0, 0, 72], ![0, 0, 0, 0, 144, 0, 0], ![-72, 0, 0, 72, 0, 0, 0],
    ![0, 0, 72, 0, 0, 0, -72], ![0, 144, 0, 0, 0, -144, 0], ![0, 0, 0, 0, -144, 0, 0],
    ![72, 0, 0, -72, 0, 0, 0]]

/-- The scaled centre value of `w` is at most `M` in the norm `|A| + 2 |B|`. -/
def boundCheck (M : ℕ) (w : List (Fin 7)) : Bool :=
  match cubicVal w with
  | some v => decide (v.1.natAbs + 2 * v.2.natAbs ≤ M * (4 ^ 16 * 3 ^ 14))
  | none => false

set_option maxRecDepth 100000

theorem stationary_check : ∀ i : Fin 7, cubicVal [i] = some (0, 0) := by
  decide +kernel

theorem hessian_check :
    ∀ i j : Fin 7, cubicVal [i, j] = some (hessA i j * K4, hessB i j * K4) := by
  decide +kernel

theorem third_check : ∀ a b c : Fin 7, a ≤ b → b ≤ c → boundCheck 400 [a, b, c] = true := by
  decide +kernel

theorem fourth_check :
    ∀ a b c d : Fin 7, a ≤ b → b ≤ c → c ≤ d → boundCheck 4000 [a, b, c, d] = true := by
  decide +kernel

/-! ### The Hessian margin -/

/-- The centre Hessian entry `(hessA + hessB √3) / 4`. -/
noncomputable def hessEntry (i j : Fin 7) : ℝ :=
  ((hessA i j : ℝ) + (hessB i j : ℝ) * Real.sqrt 3) / 4

/-- The seven linear forms of the `LDLᵀ` decomposition of `H - 12 I`. -/
noncomputable def ell (v : Coordinates) : Fin 7 → ℝ :=
  ![v 0 + (-3/5 : ℝ) * v 1 + (-3/10 : ℝ) * v 2 * Real.sqrt 3 + (-3/5 : ℝ) * v 5 +
      (3/10 : ℝ) * v 6 * Real.sqrt 3,
    v 1 + (-36/653 : ℝ) * v 2 * Real.sqrt 3 + (-120/653 : ℝ) * v 3 +
      (120/653 : ℝ) * v 4 * Real.sqrt 3 + (-27/653 : ℝ) * v 5 + (36/653 : ℝ) * v 6 * Real.sqrt 3,
    v 2 * Real.sqrt 3 + (20916/28085 : ℝ) * v 3 + (10428/28085 : ℝ) * v 4 * Real.sqrt 3 +
      (-14688/28085 : ℝ) * v 5 + (-25479/56170 : ℝ) * v 6 * Real.sqrt 3,
    v 3 + (1566/97027 : ℝ) * v 4 * Real.sqrt 3 + (-408/581 : ℝ) * v 5 +
      (-141/668 : ℝ) * v 6 * Real.sqrt 3,
    v 4 * Real.sqrt 3 + (-724446/252485 : ℝ) * v 5 + (754719/1009940 : ℝ) * v 6 * Real.sqrt 3,
    v 5 + (3897/14588 : ℝ) * v 6 * Real.sqrt 3,
    v 6 * Real.sqrt 3]

/-- The positive weights of the decomposition. -/
noncomputable def sosWeight : Fin 7 → ℝ :=
  ![(60 : ℝ), (1959 / 10 : ℝ), (28085 / 1306 : ℝ), (1164324 / 28085 : ℝ), (1009940 / 97027 : ℝ),
    (21094248 / 252485 : ℝ), (100889 / 29176 : ℝ)]

/-- `H - 12 I` is a sum of squares with positive weights: an exact `LDLᵀ` decomposition in the
coordinates `v i` for `i ∈ {0, 1, 3, 5}` and `√3 v i` for `i ∈ {2, 4, 6}`. The least eigenvalue
of `H` is about `14.01`. -/
theorem hessian_sos (v : Coordinates) :
    ∑ i : Fin 7, ∑ j : Fin 7, v i * hessEntry i j * v j -
        12 * ∑ i : Fin 7, v i ^ 2 =
      ∑ k : Fin 7, sosWeight k * ell v k ^ 2 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp only [Fin.sum_univ_seven, hessEntry, hessA, hessB, ell, sosWeight, Matrix.cons_val]
  push_cast
  linear_combination ((-55/2 : ℝ) * v 2 ^ 2 + (-12 : ℝ) * v 2 * v 4 + (63/2 : ℝ) * v 2 * v 6 +
      (-20 : ℝ) * v 4 ^ 2 + (-12 : ℝ) * v 4 * v 6 + (-55/2 : ℝ) * v 6 ^ 2) * h3

/-- The Hessian margin: `12 |v|² ≤ vᵀ H v`. -/
theorem hessian_margin (v : Coordinates) :
    12 * ∑ i : Fin 7, v i ^ 2 ≤
      ∑ i : Fin 7, ∑ j : Fin 7, v i * hessEntry i j * v j := by
  have h := hessian_sos v
  have hw : ∀ k, 0 ≤ sosWeight k := by
    intro k
    fin_cases k <;> simp [sosWeight] <;> norm_num
  have hnn : 0 ≤ ∑ k : Fin 7, sosWeight k * ell v k ^ 2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (sq_nonneg _)
  linarith

end FivePointEnergy.Tasks.G2.Task_G2_N
