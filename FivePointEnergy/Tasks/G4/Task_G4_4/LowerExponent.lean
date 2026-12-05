module

public import FivePointEnergy.TaskStatements.Numerics.G4
import FivePointEnergy.Tasks.G4.Task_G4_4.LowerExponent.Numeric
import FivePointEnergy.Tasks.G4.Task_G4_4.UpperExponent
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The lower exponent slice of Critical II. The certified spatial grid maps each
representative to either a verified numerical tile or an existing exponent-face theorem. -/

namespace FivePointEnergy.Tasks.G4.Task_G4_4.LowerExponent

open FivePointEnergy.TaskStatements.G4 (theta)
open FivePointEnergy.TaskStatements.Numerics.G4 (BoxResults ClosedBox Exponent15)
open UpperExponent.Certificate (Box PositiveOn)
open Certificate

public abbrev Statement : Prop := FivePointEnergy.TaskStatements.Numerics.G4.LowerExponent

private def gridLo (i : Fin 21) : ℚ := (43 + i.val) / 64
private def gridHi (i : Fin 21) : ℚ := gridLo i + 1 / 64

private theorem grid_covers {x : ℝ} (hx : x ∈ broadInterval) :
    ∃ i : Fin 21, x ∈ Set.Icc (gridLo i : ℝ) (gridHi i : ℝ) := by
  by_cases hx1 : x = 1
  · subst x
    exact ⟨20, by norm_num [gridLo, gridHi, Set.mem_Icc]⟩
  have h0 : 0 ≤ 64 * x - 43 := by linarith [hx.1]
  have h21 : 64 * x - 43 < 21 := by linarith [lt_of_le_of_ne hx.2 hx1]
  let i : Fin 21 := ⟨⌊64 * x - 43⌋₊, (Nat.floor_lt h0).2 h21⟩
  refine ⟨i, ?_, ?_⟩
  · simp only [gridLo, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat, Rat.cast_natCast, i]
    linarith [Nat.floor_le h0]
  · simp only [gridHi, gridLo, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat, Rat.cast_natCast, i]
    linarith [Nat.lt_floor_add_one (64 * x - 43)]

set_option maxRecDepth 4096 in
private theorem cell_covers : ∀ i j : Fin 21, i ≤ j →
    let b := (cellTile i j).box
    b.x ≤ gridLo i ∧ gridHi i ≤ b.x + b.side ∧
    b.y ≤ gridLo j ∧ gridHi j ≤ b.y + b.side := by
  decide +kernel

private theorem tile_exponents (t : Tile) : t.box.lo = 13 ∧ t.box.hi = 57 / 4 := by
  cases t with
  | critical => exact ⟨rfl, rfl⟩
  | regional _ => exact ⟨rfl, rfl⟩
  | numeric i => fin_cases i <;> exact ⟨rfl, rfl⟩

private theorem upper_face (boxes : BoxResults) : Exponent15 :=
  UpperExponent.proof boxes 15 ⟨by norm_num, le_rfl⟩

private theorem tile_positive (t : Tile) : PositiveOn t.box := by
  cases t with
  | numeric i => exact numeric_positive i
  | critical =>
      intro boxes s x y h
      have hs : s ∈ Set.Icc (13 : ℝ) (57 / 4) := by
        simpa [Tile.box, Box.real] using h.1
      refine CentralExponent.positive (upper_face boxes) ⟨hs.1, hs.2.trans (by norm_num)⟩ ?_ ?_
      · convert h.2.1 using 1
        norm_num [Tile.box, Box.real, criticalInterval]
      · convert h.2.2 using 1
        norm_num [Tile.box, Box.real, criticalInterval]
  | regional i =>
      intro boxes s x y h
      have hs : s ∈ Set.Icc (13 : ℝ) (57 / 4) := by
        simpa [Tile.box, Box.real] using h.1
      have hx : (RegionalExponent.xHi i : ℝ) = (RegionalExponent.xLo i : ℝ) + 1 / 64 := by
        push_cast [RegionalExponent.xHi, RegionalExponent.xLo]
        ring
      have hy : (RegionalExponent.yHi i : ℝ) = (RegionalExponent.yLo i : ℝ) + 1 / 64 := by
        push_cast [RegionalExponent.yHi, RegionalExponent.yLo]
        ring
      refine RegionalExponent.positive (upper_face boxes) i ⟨hs.1, hs.2.trans (by norm_num)⟩ ?_ ?_
      · rw [hx]
        simpa [Tile.box, Box.real] using h.2.1
      · rw [hy]
        simpa [Tile.box, Box.real] using h.2.2

private theorem representative (boxes : BoxResults) {s x y : ℝ} {i j : Fin 21}
    (hij : i ≤ j) (hs : s ∈ Set.Icc 13 (57 / 4))
    (hx : x ∈ Set.Icc (gridLo i : ℝ) (gridHi i : ℝ))
    (hy : y ∈ Set.Icc (gridLo j : ℝ) (gridHi j : ℝ)) : 0 < theta s x y := by
  let tile := cellTile i j
  let b := tile.box
  obtain ⟨hxl, hxh, hyl, hyh⟩ := cell_covers i j hij
  obtain ⟨hl, hh⟩ := tile_exponents tile
  apply tile_positive tile boxes s x y
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · change s ∈ Set.Icc (b.lo : ℝ) (b.hi : ℝ)
    simpa [b, hl, hh] using hs
  · change (b.x : ℝ) ≤ x
    exact (Rat.cast_le.mpr hxl).trans hx.1
  · change x ≤ (b.x : ℝ) + b.side
    exact hx.2.trans (by exact_mod_cast hxh)
  · change (b.y : ℝ) ≤ y
    exact (Rat.cast_le.mpr hyl).trans hy.1
  · change y ≤ (b.y : ℝ) + b.side
    exact hy.2.trans (by exact_mod_cast hyh)

public theorem proof : Statement := by
  intro boxes s hs x hx y hy
  obtain ⟨i, hi⟩ := grid_covers hx
  obtain ⟨j, hj⟩ := grid_covers hy
  rcases le_total i j with hij | hji
  · exact representative boxes hij hs hi hj
  · rw [theta, Task_G4_1.axisEnergy_symm s x y (by linarith [hs.1])
        (Task_G4_1.broadInterval_pos hx) (Task_G4_1.broadInterval_pos hy), ← theta]
    exact representative boxes hji hs hj hi

end FivePointEnergy.Tasks.G4.Task_G4_4.LowerExponent
