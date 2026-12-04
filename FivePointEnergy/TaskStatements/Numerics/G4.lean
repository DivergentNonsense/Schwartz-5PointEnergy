module

public import FivePointEnergy.TaskStatements.G4
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Audited scopes for the closed-box certificates in the two parts of Critical II. -/

@[expose] public section

noncomputable section

namespace FivePointEnergy.TaskStatements.Numerics.G4

open FivePointEnergy.TaskStatements.G4

/-- A closed exponent interval times a closed spatial square. -/
structure ClosedBox where
  sLower : ℝ
  sUpper : ℝ
  xLower : ℝ
  yLower : ℝ
  side : ℝ

def ClosedBox.Contains (B : ClosedBox) (s x y : ℝ) : Prop :=
  s ∈ Set.Icc B.sLower B.sUpper ∧
  x ∈ Set.Icc B.xLower (B.xLower + B.side) ∧
  y ∈ Set.Icc B.yLower (B.yLower + B.side)

def ClosedBox.Admissible (B : ClosedBox) : Prop :=
  B.sLower ∈ Set.Icc 13 16 ∧ B.sUpper ∈ Set.Icc 13 16 ∧ B.sLower ≤ B.sUpper ∧
  0 ≤ B.side ∧
  B.xLower ∈ broadInterval ∧ B.xLower + B.side ∈ broadInterval ∧
  B.yLower ∈ broadInterval ∧ B.yLower + B.side ∈ broadInterval

def ClosedBox.bisectExponent (B : ClosedBox) (upper : Bool) : ClosedBox :=
  let midpoint := (B.sLower + B.sUpper) / 2
  if upper then { B with sLower := midpoint } else { B with sUpper := midpoint }

def ClosedBox.quarterSquare (B : ClosedBox) (right top : Bool) : ClosedBox :=
  let half := B.side / 2
  { B with
    xLower := if right then B.xLower + half else B.xLower
    yLower := if top then B.yLower + half else B.yLower
    side := half }

def ClosedBox.VertexMargin (B : ClosedBox) : Prop :=
  ∀ s ∈ ({B.sLower, B.sUpper} : Set ℝ),
  ∀ x ∈ ({B.xLower, B.xLower + B.side} : Set ℝ),
  ∀ y ∈ ({B.yLower, B.yLower + B.side} : Set ℝ),
    (B.sUpper - B.sLower) ^ 2 / 512 + B.side ^ 2 < theta s x y

/-- Common remainder, energy-leaf rule and closed covering rules for both computations. -/
structure BoxResults : Prop where
  remainder : vertexRemainder
  positive : ∀ B : ClosedBox, B.Admissible → B.VertexMargin →
    ∀ s x y : ℝ, B.Contains s x y → 0 < theta s x y
  bisectCovers : ∀ (B : ClosedBox) (s x y : ℝ), B.Contains s x y →
    ∃ upper : Bool, (B.bisectExponent upper).Contains s x y
  quarterCovers : ∀ (B : ClosedBox) (s x y : ℝ), B.Contains s x y →
    ∃ right top : Bool, (B.quarterSquare right top).Contains s x y

/-- Common proof uses the verified energy formula and the two second-derivative bounds. -/
def BoxSoundness : Prop := G4_1 → G4_3 → G4_8 → BoxResults

def ExponentComparison (lo hi : ℝ) : Prop :=
  ∀ s ∈ Set.Icc lo hi, ∀ x ∈ broadInterval, ∀ y ∈ broadInterval, 0 < theta s x y

/-- Strict comparison on the complete broad square, including both exponent faces. -/
def LowerExponent : Prop := BoxResults → ExponentComparison 13 (57 / 4)

def MiddleExponent : Prop := BoxResults → ExponentComparison (57 / 4) (59 / 4)

def UpperExponent : Prop := BoxResults → ExponentComparison (59 / 4) 15

/-- The common exponent face may be supplied by the upper slice of G4-4. -/
def Exponent15 : Prop :=
  ∀ x ∈ broadInterval, ∀ y ∈ broadInterval, 0 < theta 15 x y

def SideComparison (target : ℝ → Prop) : Prop :=
  ∀ s ∈ Set.Icc 15 sPlus, ∀ x ∈ broadInterval, ∀ y ∈ broadInterval,
    target x → 0 < theta s x y

/-- Positivity on the strict lower side of the central square, including both exponent faces. -/
def LowerSide : Prop := BoxResults → Exponent15 → SideComparison (fun x => x < 55 / 64)

/-- Positivity on the strict upper side of the central square, including both exponent faces. -/
def UpperSide : Prop := BoxResults → Exponent15 → SideComparison (fun x => 56 / 64 < x)

theorem g4_4_of_slices (boxes : BoxResults)
    (lower : LowerExponent) (middle : MiddleExponent) (upper : UpperExponent) : G4_4 := by
  refine ⟨?_, boxes.remainder⟩
  intro s hs x hx y hy
  by_cases hl : s ≤ (57 : ℝ) / 4
  · exact lower boxes s ⟨hs.1, hl⟩ x hx y hy
  by_cases hm : s ≤ (59 : ℝ) / 4
  · exact middle boxes s ⟨(lt_of_not_ge hl).le, hm⟩ x hx y hy
  · exact upper boxes s ⟨(lt_of_not_ge hm).le, hs.2⟩ x hx y hy

private theorem theta_swap (geometry : G4_1) {s x y : ℝ}
    (hs : 0 < s) (hx : 0 < x) (hy : 0 < y) : theta s x y = theta s y x := by
  have cross : crossBase y x = crossBase x y := by
    unfold crossBase
    rw [mul_comm (1 + y ^ 2) (1 + x ^ 2), add_comm (y ^ 2) (x ^ 2)]
  unfold theta
  rw [geometry.axis_formula x y s hx hy hs, geometry.axis_formula y x s hy hx hs]
  unfold otherPairEnergy
  rw [cross]
  ring

theorem g4_9_of_sides (geometry : G4_1) (boxes : BoxResults) (first : G4_4)
    (lower : LowerSide) (upper : UpperSide) : G4_9 := by
  have endpoint : Exponent15 :=
    fun x hx y hy => first.1 15 ⟨by norm_num, le_rfl⟩ x hx y hy
  have high : highComparison := by
    intro s hs x hx y hy outside
    have side (u v : ℝ) (hu : u ∈ broadInterval) (hv : v ∈ broadInterval)
        (hout : u ∉ criticalInterval) : 0 < theta s u v := by
      have hc : u < (55 : ℝ) / 64 ∨ (56 : ℝ) / 64 < u := by
        simpa only [criticalInterval, Set.mem_Icc, not_and_or, not_le] using hout
      exact hc.elim (lower boxes endpoint s hs u hu v hv) (upper boxes endpoint s hs u hu v hv)
    rcases outside with hout | hout
    · exact side x y hx hy hout
    · rw [theta_swap geometry (lt_of_lt_of_le (by norm_num) hs.1)
        (lt_of_lt_of_le (by norm_num) hx.1) (lt_of_lt_of_le (by norm_num) hy.1)]
      exact side y x hy hx hout
  refine ⟨high, ?_⟩
  intro x hx y hy
  exact ⟨fun s hs => sub_pos.mp (first.1 s hs x hx y hy),
    fun outside s hs => sub_pos.mp (high s hs x hx y hy outside)⟩

end FivePointEnergy.TaskStatements.Numerics.G4
