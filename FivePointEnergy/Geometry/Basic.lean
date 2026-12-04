module

public import SphericalGeometry.Foundation.Model
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! The unit sphere and the unordered-pair energy of a labelled configuration. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FivePointEnergy

abbrev E3 := SphericalGeometry.E3

abbrev UnitSphere := SphericalGeometry.UnitSphere

abbrev Plane := EuclideanSpace ℝ (Fin 2)

abbrev Config (n : ℕ) := Fin n → UnitSphere

/-- The product of coordinate axes equipped with the Euclidean norm. -/
def plane (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

@[simp] theorem plane_zero (x y : ℝ) : plane x y 0 = x := rfl

@[simp] theorem plane_one (x y : ℝ) : plane x y 1 = y := rfl

/-- The labels name distinct sphere points. -/
def Valid {n : ℕ} (X : Config n) : Prop := Function.Injective X

/-- Congruence permits an orthogonal map of the ambient space and a relabelling. -/
def Congruent {n : ℕ} (X Y : Config n) : Prop :=
  ∃ (Q : E3 ≃ₗᵢ[ℝ] E3) (σ : Equiv.Perm (Fin n)),
    ∀ i, Q (X i : E3) = (Y (σ i) : E3)

/-- The squared length of a chord of the unit sphere. -/
def chordSq (p q : UnitSphere) : ℝ := dist (p : E3) (q : E3) ^ 2

@[simp] theorem chordSq_self (p : UnitSphere) : chordSq p p = 0 := by
  simp [chordSq]

theorem chordSq_comm (p q : UnitSphere) : chordSq p q = chordSq q p := by
  rw [chordSq, chordSq, dist_comm]

theorem chordSq_nonneg (p q : UnitSphere) : 0 ≤ chordSq p q := sq_nonneg _

theorem chordSq_pos {p q : UnitSphere} (h : p ≠ q) : 0 < chordSq p q :=
  sq_pos_of_pos (dist_pos.mpr (fun h' => h (Subtype.ext h')))

theorem chordSq_le_four (p q : UnitSphere) : chordSq p q ≤ 4 := by
  have h := dist_triangle (p : E3) 0 (q : E3)
  rw [dist_zero_right, dist_zero_left, SphericalGeometry.sphere_norm,
    SphericalGeometry.sphere_norm] at h
  unfold chordSq
  nlinarith [dist_nonneg (x := (p : E3)) (y := (q : E3))]

/-- Energy for a potential on squared chord lengths, with each pair counted once. -/
def energy {n : ℕ} (F : ℝ → ℝ) (X : Config n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then F (chordSq (X i) (X j)) else 0

/-- The auxiliary polynomial potential in Schwartz's squared-chord variable. -/
def G (k : ℕ) (u : ℝ) : ℝ := (4 - u) ^ k

/-- The signed power-law potential in the squared-chord variable. -/
def riesz (s u : ℝ) : ℝ :=
  if 0 < s then u ^ (-s / 2) else if s < 0 then -(u ^ (-s / 2)) else 0

end FivePointEnergy
