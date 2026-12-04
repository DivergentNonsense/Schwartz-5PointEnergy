module

public import FivePointEnergy.Geometry.Regions

@[expose] public section

namespace FivePointEnergy

/-- Schwartz v4 §3.7 extends the upper bound on the first horizontal coordinate to 4. -/
def omegaStar : Set Parameters :=
  {p | evenAvatar p ∧
    (∀ j : Fin 3, ‖p j.succ‖ ≤ ‖p 0‖ ∧ ‖p j.succ‖ < (3 : ℝ) / 2) ∧
    p 1 1 ≤ p 2 1 ∧ p 2 1 ≤ p 3 1 ∧ 0 ≤ p 2 1 ∧
    0 < p 0 0 ∧ p 0 0 ≤ 4 ∧ p 0 1 = 0}

end FivePointEnergy
