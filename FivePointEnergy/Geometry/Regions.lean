module

public import FivePointEnergy.Geometry.Stereographic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity

@[expose] public section

noncomputable section

namespace FivePointEnergy

abbrev Parameters := Fin 4 → Plane
abbrev Coordinates := EuclideanSpace ℝ (Fin 7)

def fromCoordinates (q : Coordinates) : Parameters :=
  ![plane (q 0) 0, plane (q 1) (q 2), plane (q 3) (q 4), plane (q 5) (q 6)]

def tbpCenter : Coordinates :=
  WithLp.toLp 2 ![1, 0, -(Real.sqrt 3 / 3), -1, 0, 0, Real.sqrt 3 / 3]

def localCube : Set Coordinates :=
  {q | ∀ i, |q i - tbpCenter i| ≤ (1 : ℝ) / 2 ^ (17 : ℕ)}

def omega0 : Set Parameters :=
  fromCoordinates '' localCube

def evenAvatar (p : Parameters) : Prop := by
  classical
  exact Even (Finset.univ.filter (fun j : Fin 4 => ‖p j‖ ≤ (1 : ℝ) / 2)).card

def omega : Set Parameters :=
  {p | evenAvatar p ∧
    (∀ j : Fin 3, ‖p j.succ‖ ≤ ‖p 0‖ ∧ ‖p j.succ‖ < (3 : ℝ) / 2) ∧
    p 1 1 ≤ p 2 1 ∧ p 2 1 ≤ p 3 1 ∧ 0 ≤ p 2 1 ∧
    0 < p 0 0 ∧ p 0 0 ≤ 2 ∧ p 0 1 = 0}

def upsilon : Set Parameters :=
  {p | (∀ j : Fin 3, ‖p j.succ‖ ≤ ‖p 0‖) ∧
    (433 : ℝ) ≤ 512 * p 0 0 ∧ 512 * p 0 0 ≤ 498 ∧ p 0 1 = 0 ∧
    -16 ≤ 512 * p 1 0 ∧ 512 * p 1 0 ≤ 16 ∧
    -464 ≤ 512 * p 1 1 ∧ 512 * p 1 1 ≤ -349 ∧
    -498 ≤ 512 * p 2 0 ∧ 512 * p 2 0 ≤ -400 ∧
    0 ≤ 512 * p 2 1 ∧ 512 * p 2 1 ≤ 24 ∧
    -16 ≤ 512 * p 3 0 ∧ 512 * p 3 0 ≤ 16 ∧
    349 ≤ 512 * p 3 1 ∧ 512 * p 3 1 ≤ 464}

def axisParameters (x y : ℝ) : Parameters :=
  ![plane x 0, plane 0 (-y), plane (-x) 0, plane 0 y]

def axisSymmetric : Set Parameters :=
  {p | ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ p = axisParameters x y}

def broadInterval : Set ℝ := Set.Icc (43 / 64) 1
def criticalInterval : Set ℝ := Set.Icc (55 / 64) (56 / 64)

def axisEnergy (s x y : ℝ) : ℝ :=
  energy (riesz s) (avatar (axisParameters x y))

def diagonalEnergy (s t : ℝ) : ℝ := axisEnergy s t t

def pyramid (t : ℝ) : Config 5 := avatar (axisParameters t t)

def isPyramid (X : Config 5) : Prop := ∃ t : ℝ, 0 < t ∧ Congruent X (pyramid t)

def sPlus : ℝ := 15 + 25 / 512

end FivePointEnergy
