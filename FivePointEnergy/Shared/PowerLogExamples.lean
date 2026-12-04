module

import FivePointEnergy.Shared.PowerLogBounds
import Mathlib.Tactic.NormNum

namespace FivePointEnergy

/-- The base crosses one and the exponent crosses zero. -/
example {x s : ℝ} (hx : x ∈ Set.Icc (1 / 4 : ℝ) 4)
    (hs : s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    x ^ s ∈ Set.Icc (1 / 2 : ℝ) 2 := by
  have h := rpowRectangleCheck_sound (x := x) (s := s)
    (a := 1/4) (b := 4) (n₀ := -1) (d₀ := 2) (n₁ := 1) (d₁ := 2)
    (lo := 1/2) (hi := 2) (by decide +kernel)
  simpa using h (by simpa using hx) (by simpa using hs)

/-- A point enclosure useful for log-power derivative calculations. -/
example : Real.log 2 ∈ Set.Icc (69314 / 100000 : ℝ) (69315 / 100000) := by
  have h := logCheck_sound (x := 2) (n := 6)
    (lo := 69314/100000) (hi := 69315/100000) (by decide +kernel)
  norm_num at h ⊢
  exact h

/-- A single enclosure covers logarithms on both sides of one. -/
example {x : ℝ} (hx : x ∈ Set.Icc (1 / 2 : ℝ) 2) :
    Real.log x ∈ Set.Icc (-6932 / 10000 : ℝ) (6932 / 10000) := by
  have h := logRectangleCheck_sound (x := x) (a := 1/2) (b := 2) (n := 5)
    (lo := -6932/10000) (hi := 6932/10000) (by decide +kernel)
  have hh := h (by simpa using hx)
  norm_num at hh ⊢
  exact hh

end FivePointEnergy


