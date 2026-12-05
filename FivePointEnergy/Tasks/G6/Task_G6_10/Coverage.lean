module

public import FivePointEnergy.TaskStatements.G6
import FivePointEnergy.Tasks.G6.Task_G6_2.Upsilon
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! The true competition domain is covered by four fixed preliminary leaves.
Unlike the starred rectangle product, it imposes a nonnegative height on
component 2. Its zero-height face can use the upper closed leaf. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Task_G6_10.Coverage

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

/-- The two parameters select the nonnegative halves of the first and third square's x axis. -/
def shardPath (east₁ east₃ : Bool) : List (Fin 4) :=
  [0, if east₁ then 1 else 0, if east₁ then 3 else 2, 3, 1,
    if east₃ then 2 else 3, if east₃ then 0 else 1]

/-- Closed bounds, in the same component order as the fixed mother tree. -/
def shardRoot (east₁ east₃ : Bool) : Block :=
  ![rect 1 0 1 0 0,
    if east₁ then rect 1 0 1 (-1) 0 else rect 1 (-1) 0 (-1) 0,
    rect 1 (-1) 0 0 1,
    if east₃ then rect 1 0 1 0 1 else rect 1 (-1) 0 0 1]

/-- Every displayed box is exactly the fixed preliminary leaf at its registered path. -/
theorem leaf_decoded (east₁ east₃ : Bool) :
    preliminaryPartition.leafBlock initial (shardPath east₁ east₃) =
      some (shardRoot east₁ east₃) := by
  cases east₁ <;> cases east₃ <;>
    simp [shardPath, preliminaryPartition, Partition.uniformQuarter, Partition.leafBlock] <;>
    funext i <;> fin_cases i <;>
    norm_num [xyChild, xChild, replace, xHalf, yHalf, initial, shardRoot, rect]

private theorem y₂_nonneg (x : Configuration) (hx : parametersOf x ∈ FivePointEnergy.upsilon) :
    0 ≤ (x 2).2 := by
  have h : (0 : ℝ) ≤ 512 * parametersOf x 2 1 := hx.2.2.2.2.2.2.2.2.2.2.1
  change 0 ≤ 512 * (x 2).2 at h
  linarith

/-- All points of the real competition domain lie in a retained closed preliminary leaf. -/
theorem upsilon_covered (x : Configuration) (hx : parametersOf x ∈ FivePointEnergy.upsilon) :
    ∃ east₁ east₃ : Bool,
      preliminaryPartition.leafBlock initial (shardPath east₁ east₃) =
        some (shardRoot east₁ east₃) ∧ Contains (shardRoot east₁ east₃) x := by
  have hs := Task_G6_2.Upsilon.contains_of_mem_upsilon x hx
  have h0 := hs 0
  have h1 := hs 1
  have h2 := hs 2
  have h3 := hs 3
  have hy := y₂_nonneg x hx
  norm_num [Rect.Contains, FivePointEnergy.G6.upsilon, rect] at h0 h1 h2 h3
  let e₁ : Bool := decide (0 ≤ (x 1).1)
  let e₃ : Bool := decide (0 ≤ (x 3).1)
  refine ⟨e₁, e₃, leaf_decoded e₁ e₃, ?_⟩
  intro i
  fin_cases i
  · norm_num [Rect.Contains, shardRoot, rect]
    exact ⟨by linarith [h0.1], by linarith [h0.2.1], h0.2.2.1, h0.2.2.2⟩
  · by_cases h : 0 ≤ (x 1).1 <;>
      norm_num [Rect.Contains, shardRoot, e₁, h, rect] <;>
      (repeat' apply And.intro) <;>
      linarith [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2]
  · norm_num [Rect.Contains, shardRoot, rect]
    exact ⟨by linarith [h2.1], by linarith [h2.2.1], hy, by linarith [h2.2.2.2]⟩
  · by_cases h : 0 ≤ (x 3).1 <;>
      norm_num [Rect.Contains, shardRoot, e₃, h, rect] <;>
      (repeat' apply And.intro) <;>
      linarith [h3.1, h3.2.1, h3.2.2.1, h3.2.2.2]

/-- Strict comparisons on the four retained leaves suffice for the full G6-10 domain. -/
theorem fullDomain_of_four_shards
    (h : ∀ east₁ east₃ : Bool, StrictOnBlock .g10SharpSharp (shardRoot east₁ east₃)) :
    FullDomainComparison .g10SharpSharp := by
  intro p hp
  -- Convert the plane parameters to the coordinates used by the fixed boxes.
  let x : Configuration := fun i => (p i 0, p i 1)
  have hx : parametersOf x = p := by
    funext i
    ext d
    fin_cases d <;> rfl
  have hu : parametersOf x ∈ FivePointEnergy.upsilon := hx ▸ hp
  obtain ⟨east₁, east₃, -, hmem⟩ := upsilon_covered x hu
  simpa only [hx] using h east₁ east₃ x hmem hu

end FivePointEnergy.Tasks.G6.Task_G6_10.Coverage
