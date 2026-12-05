module

public import FivePointEnergy.Tasks.G4.Task_G4_7.Common
public import FivePointEnergy.Tasks.G4.Task_G4_7.H14
public import FivePointEnergy.Tasks.G4.Task_G4_7.H16

/-!
# G4-7: the integer-exponent signs of Critical I (Schwartz v4 §7.1, Lemmas 7.1–7.4)

Delivery for `FivePointEnergy.Tasks.G4.Task_G4_7.proof`, target path
`FivePointEnergy/Tasks/G4/Task_G4_7.lean`.

For `x, y` in the critical interval `I = [55/64, 56/64]` and `z = diagonalMap x y` the task
records five rational signs at the exponents `s = 2, 14, 16`:

* `2 * a z ≤ a x + a y` and `c x y ≤ c z z` (weak, with strictness off the diagonal for the
  cross bases), together with `b < 1 / 2` and `c > 1 / 2`;
* `H₂ (x, y) ≤ H₂ (z, z)`, `H₁₄ (z, z) ≤ H₁₄ (x, y)` and `H₁₆ (z, z) ≤ H₁₆ (x, y)` on the closed
  square, strict when `x ≠ y`.

The real powers are rewritten to integer powers first (`Common.otherPairEnergy_*`), so that
`Δ H_{2 n}` becomes a polynomial in `m = (x + y) / 2` and `d = (x - y) / 2` with `z = m + 2 d²`.
The low-degree signs and the cross-chord order are proved in `Task_G4_7/Common` from the
exact identities `2 (b x + b y - 2 b z) = w (1 - 4 m - 4 w)` and
`8 z² (m² + w) (c z z - c x y) = w P m w`.  The exponent-14 and exponent-16 signs are the two
internal certificate modules `Task_G4_7/H14` and `Task_G4_7/H16`: a cell theorem
`Δ H_{2 n} ≥ w * B n L U` on `[L, U] ⊆ I` (from the convexity remainder of `b ^ n`, the tangent
bound and the secant bound of the cross bases), the rational checks `B 7 > 1/10000` on the
32-cell grid and `B 8 > 1/500` on the 4-cell grid, and the closed cover of `I` by the cells.
On the diagonal `w = 0` all three differences vanish; off it they are strict.
-/

@[expose] public section

noncomputable section

namespace FivePointEnergy.Tasks.G4.Task_G4_7

open FivePointEnergy (criticalInterval)
open FivePointEnergy.TaskStatements.G4 (oppositeBase poleBase crossBase otherPairEnergy)
open FivePointEnergy.Contracts (diagonalMap)
open FivePointEnergy.Tasks.G4.Task_G4_1 (diagonalMap_mem_criticalInterval)
open FivePointEnergy.Tasks.G4.Task_G4_7.Common

/-- Weak sign of the exponent-2 difference on the closed critical square. -/
theorem H2_weak {x y : ℝ} (hx : x ∈ criticalInterval) (hy : y ∈ criticalInterval) :
    otherPairEnergy 2 x y ≤ otherPairEnergy 2 (diagonalMap x y) (diagonalMap x y) := by
  rw [otherPairEnergy_two, otherPairEnergy_two]
  linarith [energyN_one_nonpos hx hy]

/-- Strict sign of the exponent-2 difference off the diagonal. -/
theorem H2_strict {x y : ℝ} (hx : x ∈ criticalInterval) (hy : y ∈ criticalInterval)
    (hxy : x ≠ y) :
    otherPairEnergy 2 x y < otherPairEnergy 2 (diagonalMap x y) (diagonalMap x y) := by
  rw [otherPairEnergy_two, otherPairEnergy_two]
  linarith [energyN_one_neg_of_ne hx hy hxy]

theorem proof : FivePointEnergy.TaskStatements.G4.G4_7 := by
  intro x hx y hy
  dsimp only
  have hz := diagonalMap_mem_criticalInterval hx hy
  exact ⟨two_oppositeBase_le hx hy, crossBase_le hx hy,
    poleBase_lt_half hx, poleBase_lt_half hy, poleBase_lt_half hz,
    crossBase_gt_half hx hy, crossBase_gt_half hz hz,
    H2_weak hx hy, H14.weak hx hy, H16.weak hx hy,
    fun _ _ hxy => ⟨H2_strict hx hy hxy, H14.strict hx hy hxy, H16.strict hx hy hxy⟩⟩

end FivePointEnergy.Tasks.G4.Task_G4_7

-- Local axiom audit (the project's `verify_task.py` repeats this on the delivered module).
#print axioms FivePointEnergy.Tasks.G4.Task_G4_7.proof
