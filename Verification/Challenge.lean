module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import FivePointEnergy.G6.Checker

open scoped InnerProductSpace

public section

namespace FivePointEnergy

theorem biquadratic_chord_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x y : V) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (4 - ‖x - y‖ ^ 2) ^ 2 = 4 * (1 + ⟪x, y⟫_ℝ) ^ 2 := by
  sorry

theorem tumanovPyramidEnergy_gt (r : ℝ) (hr : 6 * r ^ 3 + 3 * r + 1 = 0) :
    (27 : ℝ) / 4 < 4 * (r + 1) ^ 2 + 4 * (r ^ 2 + 1) ^ 2 + 2 * (2 * r ^ 2) ^ 2 := by
  sorry

end FivePointEnergy

namespace FivePointEnergy.G6

theorem g4_checked : check .g4 root4 tree4 = true := by
  sorry

theorem g10sharp_checked : check .g10sharp root10 tree10 = true := by
  sorry

end FivePointEnergy.G6
