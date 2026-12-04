module

public import FivePointEnergy.Contracts.SevenGroups

/-! Statement interfaces for the stages of the first symmetrization in Schwartz §6. -/

@[expose] public section

noncomputable section

namespace FivePointEnergy.TaskStatements.G3

open FivePointEnergy.Contracts

/-- Rotate the vector from point 2 to point 0 onto the positive horizontal axis. -/
def rotateAvatar (p : Parameters) : Parameters :=
  let dx := p 0 0 - p 2 0
  let dy := p 2 1 - p 0 1
  let length := Real.sqrt (dx ^ 2 + dy ^ 2)
  fun i => plane ((dx * p i 0 - dy * p i 1) / length)
    ((dy * p i 0 + dx * p i 1) / length)

/-- The rotated box of §6.1, including the norm order and the shared height. -/
def rotatedBox : Set Parameters :=
  {p | (∀ j : Fin 3, ‖p j.succ‖ ≤ ‖p 0‖) ∧
    512 * p 0 0 ∈ Set.Icc (432 : ℝ) 498 ∧ 512 * p 0 1 ∈ Set.Icc (-16 : ℝ) 16 ∧
    512 * p 1 0 ∈ Set.Icc (-32 : ℝ) 32 ∧ 512 * p 1 1 ∈ Set.Icc (-465 : ℝ) (-348) ∧
    512 * p 2 0 ∈ Set.Icc (-498 : ℝ) (-400) ∧ 512 * p 2 1 ∈ Set.Icc (-16 : ℝ) 16 ∧
    512 * p 3 0 ∈ Set.Icc (-32 : ℝ) 32 ∧ 512 * p 3 1 ∈ Set.Icc (348 : ℝ) 465 ∧
    p 0 1 = p 2 1}

def horizontalStep (p : Parameters) : Parameters :=
  let x := (p 0 0 - p 2 0) / 2
  ![plane x (p 0 1), plane 0 (p 1 1), plane (-x) (p 2 1), plane 0 (p 3 1)]

def horizontalBox : Set Parameters :=
  {p | ∃ x h l u : ℝ,
    512 * x ∈ Set.Icc (416 : ℝ) 498 ∧ 512 * h ∈ Set.Icc (-16 : ℝ) 16 ∧
    512 * l ∈ Set.Icc (-465 : ℝ) (-348) ∧ 512 * u ∈ Set.Icc (348 : ℝ) 465 ∧
    p = ![plane x h, plane 0 l, plane (-x) h, plane 0 u]}

def verticalStep (p : Parameters) : Parameters :=
  axisParameters (p 0 0) ((p 3 1 - p 1 1) / 2)

def lerp512 (lo hi t : ℝ) : ℝ := ((1 - t) * lo + t * hi) / 512

/-- The four-variable parametrization of the two closed sign cases in B41. -/
def verticalCoordinates (sign a b c d : ℝ) : Parameters :=
  let x := lerp512 416 498 b
  let height := lerp512 0 16 d
  let halfDiff := lerp512 348 465 a
  let shift := lerp512 0 (59 * sign) c
  ![plane x height, plane 0 (-halfDiff + shift), plane (-x) height, plane 0 (halfDiff + shift)]

/-- Lemmas 6.1–6.2 and 6.10, including the common geometric inputs for B2–B4. -/
structure G3_1 : Prop where
  rotation_mem :
    ∀ p ∈ upsilon, rotateAvatar p ∈ rotatedBox
  rotation_preserves_chords :
    ∀ p ∈ upsilon, ∀ i j : Fin 5,
      chordSq (avatar (rotateAvatar p) i) (avatar (rotateAvatar p) j) =
        chordSq (avatar p i) (avatar p j)
  horizontal_mem :
    ∀ p ∈ rotatedBox, horizontalStep p ∈ horizontalBox
  steps_valid :
    ∀ p ∈ upsilon, Valid (avatar p) ∧ Valid (avatar (rotateAvatar p)) ∧
      Valid (avatar (horizontalStep (rotateAvatar p))) ∧ Valid (avatar (symmetrize p))
  composition :
    ∀ p ∈ upsilon, verticalStep (horizontalStep (rotateAvatar p)) = symmetrize p
  parameter_bounds :
    ∀ p ∈ upsilon,
      ∃ x ∈ Set.Icc (416 / 512 : ℝ) (498 / 512), ∃ y ∈ Set.Icc (348 / 512 : ℝ) (465 / 512),
        symmetrize p = axisParameters x y
  fixed :
    ∀ p ∈ upsilon, p ∈ axisSymmetric → symmetrize p = p
  vertical_parameterization :
    ∀ p ∈ horizontalBox, 0 ≤ p 0 1 →
      ∀ sign : ℝ, (sign = 1 ∨ sign = -1) → 0 ≤ sign * (p 1 1 + p 3 1) →
        ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ Set.Icc (0 : ℝ) 1,
          ∃ c ∈ Set.Icc (0 : ℝ) 1, ∃ d ∈ Set.Icc (0 : ℝ) 1,
            p = verticalCoordinates sign a b c d

def pairEnergy (s : ℝ) (p : Parameters) (i j : Fin 5) : ℝ :=
  riesz s (chordSq (avatar p i) (avatar p j))

def tripleEnergy (s : ℝ) (p : Parameters) (i j : Fin 5) : ℝ :=
  pairEnergy s p i j + pairEnergy s p i 4 + pairEnergy s p j 4

/-- B2 on both triples, with the joint equality criterion. -/
def G3_2 : Prop :=
  ∀ p ∈ upsilon, ∀ s : ℝ, 2 ≤ s →
    let q := symmetrize p
    tripleEnergy s q 0 2 ≤ tripleEnergy s p 0 2 ∧
    tripleEnergy s q 1 3 ≤ tripleEnergy s p 1 3 ∧
    ((tripleEnergy s q 0 2 = tripleEnergy s p 0 2 ∧
      tripleEnergy s q 1 3 = tripleEnergy s p 1 3) ↔ q = p)

def crossEnergy (s : ℝ) (p : Parameters) (i j k : Fin 5) : ℝ :=
  pairEnergy s p i j + pairEnergy s p i k

/-- B3, summed over the two pairs sharing the points with labels 1 and 3. -/
def G3_3 : Prop :=
  ∀ p ∈ rotatedBox, ∀ s : ℝ, 2 ≤ s →
    crossEnergy s (horizontalStep p) 1 0 2 ≤ crossEnergy s p 1 0 2 ∧
    crossEnergy s (horizontalStep p) 3 0 2 ≤ crossEnergy s p 3 0 2

/-- B42 on the positive-offset half, after reflection to nonnegative height. -/
def G3_4 : Prop :=
  ∀ p ∈ horizontalBox, 0 ≤ p 0 1 → 0 ≤ p 1 1 + p 3 1 → ∀ s : ℝ, 2 ≤ s →
    crossEnergy s (verticalStep p) 0 1 3 ≤ crossEnergy s p 0 1 3 ∧
    crossEnergy s (verticalStep p) 2 1 3 ≤ crossEnergy s p 2 1 3

/-- Theorem 3.7 with validity, interval bounds, and the equality criterion. -/
def G3_5 : Prop := Symmetrization

/-- B43 on the negative-offset half, after reflection to nonnegative height. -/
def G3_6 : Prop :=
  ∀ p ∈ horizontalBox, 0 ≤ p 0 1 → p 1 1 + p 3 1 ≤ 0 → ∀ s : ℝ, 12 ≤ s →
    crossEnergy s (verticalStep p) 0 1 3 ≤ crossEnergy s p 0 1 3 ∧
    crossEnergy s (verticalStep p) 2 1 3 ≤ crossEnergy s p 2 1 3

end FivePointEnergy.TaskStatements.G3

