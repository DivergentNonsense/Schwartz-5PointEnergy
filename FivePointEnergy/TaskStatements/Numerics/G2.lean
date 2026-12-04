module

public import FivePointEnergy.TaskStatements.G2

/-! Numerical statements for the seven base-power bounds in G2-6. -/

@[expose] public section

noncomputable section

namespace FivePointEnergy.TaskStatements.Numerics.G2

open FivePointEnergy.TaskStatements.G2
  (Coord mixedPartial northPower pairPower taylorScale usedExponents)

/-- The shared global seventh-derivative bound for both types of point pair in G2-6. -/
def PowerBound (k : ℕ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧
    (∀ (I : Fin 7 → Fin 4) (q : Coord 4), |mixedPartial I (pairPower k) q| ≤ M) ∧
    (∀ (I : Fin 7 → Fin 2) (q : Coord 2), |mixedPartial I (northPower k) q| ≤ M) ∧
    (if k = 10 then taylorScale ^ 4 * (4 * M) / 24 / 32 ≤ 37643
      else taylorScale ^ 4 * (4 * M) / 24 ≤ 1 / 2)

/-- Derivative certificates for the first three base powers. -/
def Powers123 : Prop := PowerBound 1 ∧ PowerBound 2 ∧ PowerBound 3

/-- Derivative certificates for the next three base powers. -/
def Powers456 : Prop := PowerBound 4 ∧ PowerBound 5 ∧ PowerBound 6

/-- The derivative certificate for the highest base power, including its scaling by 1/32. -/
def Power10 : Prop := PowerBound 10

/-- Assemble the `pairs` field of G2-6 from the three numerical scopes. -/
theorem pairs_of_scopes (h123 : Powers123) (h456 : Powers456) (h10 : Power10) :
    ∀ k ∈ usedExponents, PowerBound k := by
  intro k hk
  simp only [usedExponents, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h123.1
  · exact h123.2.1
  · exact h123.2.2
  · exact h456.1
  · exact h456.2.1
  · exact h456.2.2
  · exact h10

end FivePointEnergy.TaskStatements.Numerics.G2
