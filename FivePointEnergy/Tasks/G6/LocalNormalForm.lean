module

public import FivePointEnergy.Tasks.G6.LocalNormalForm.Reference
public import FivePointEnergy.Tasks.G6.Task_G6_4
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! A rational containment test for the wider local cubes in G6 closed-box replay. -/

set_option Elab.async false

@[expose] public section

namespace FivePointEnergy.Tasks.G6.LocalNormalForm

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

/-- Rational enclosures of the chart coordinates of the TBP center. -/
def centerBounds : Fin 7 → ℚ × ℚ :=
  ![(1,1), (0,0), (-577351/1000000,-577350/1000000), (-1,-1), (0,0), (0,0),
    (577350/1000000,577351/1000000)]

/-- Closed block bounds in the seven coordinates of the local chart. -/
def chartBounds (b : Block) : Fin 7 → ℚ × ℚ :=
  ![((b 0).xlo,(b 0).xhi), ((b 1).xlo,(b 1).xhi), ((b 1).ylo,(b 1).yhi),
    ((b 2).xlo,(b 2).xhi), ((b 2).ylo,(b 2).yhi), ((b 3).xlo,(b 3).xhi),
    ((b 3).ylo,(b 3).yhi)]

/-- Test containment in the wider cube using rational center enclosures. -/
def checkAnalyticCube (p : PotentialId) (b : Block) : Bool :=
  decide ((b 0).ylo = 0 ∧ (b 0).yhi = 0 ∧ ∀ i,
    (centerBounds i).2 - analyticRadius p ≤ (chartBounds b i).1 ∧
    (chartBounds b i).2 ≤ (centerBounds i).1 + analyticRadius p)

private theorem centerBounds_mem (i : Fin 7) :
    ((centerBounds i).1 : ℝ) ≤ tbpCenter i ∧ tbpCenter i ≤ ((centerBounds i).2 : ℝ) := by
  have s := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hl : (577350 / 1000000 : ℝ) ≤ Real.sqrt 3 / 3 := by
    apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
    nlinarith only [s]
  have hh : Real.sqrt 3 / 3 ≤ (577351 / 1000000 : ℝ) := by
    apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
    nlinarith only [s]
  fin_cases i <;> norm_num [centerBounds,tbpCenter,Matrix.cons_val_succ] <;> constructor <;>
    linarith only [hl,hh]

private noncomputable def cubeCoordinates (x : Configuration) : Coordinates :=
  WithLp.toLp 2 ![(x 0).1, (x 1).1, (x 1).2, (x 2).1, (x 2).2, (x 3).1, (x 3).2]

private theorem from_cubeCoordinates {x : Configuration} (hx : (x 0).2 = 0) :
    fromCoordinates (cubeCoordinates x) = parametersOf x := by
  funext i
  fin_cases i <;> simp [fromCoordinates,parametersOf,cubeCoordinates, hx]

private theorem cubeCoordinates_mem {b : Block} {x : Configuration} (hx : Contains b x) (i : Fin 7) :
    ((chartBounds b i).1 : ℝ) ≤ cubeCoordinates x i ∧ cubeCoordinates x i ≤ ((chartBounds b i).2 : ℝ) := by
  fin_cases i <;> norm_num [chartBounds,cubeCoordinates,Matrix.cons_val_succ]
  · exact ⟨(hx 0).1,(hx 0).2.1⟩
  · exact ⟨(hx 1).1,(hx 1).2.1⟩
  · exact (hx 1).2.2
  · exact ⟨(hx 2).1,(hx 2).2.1⟩
  · exact (hx 2).2.2
  · exact ⟨(hx 3).1,(hx 3).2.1⟩
  · exact (hx 3).2.2

private theorem outside_local_of_domain (p : PotentialId) {q : Parameters} (hq : q ∈ p.domain) : q ∉ omega0 := by
  cases p
  case g3 => exact hq.2
  case g4 => exact hq.2
  case g5Flat => exact hq.2
  case g6 => exact hq.2
  case g10Sharp => exact fun h => hq.2 (Or.inl h)
  case g10SharpSharp => exact fun h => Set.disjoint_left.mp upsilon_disjoint_omega0 hq h

/-- A closed box contained in the wider local cube satisfies the G6 strict comparison. -/
theorem checkAnalyticCube_sound {p : PotentialId} {b : Block} (h : checkAnalyticCube p b = true) :
    StrictOnBlock p b := by
  obtain ⟨hh₀,hh₁,hh⟩ := of_decide_eq_true h
  intro x hx hd
  have hzero : (x 0).2 = 0 := le_antisymm (by simpa [hh₁] using (hx 0).2.2.2)
    (by simpa [hh₀] using (hx 0).2.2.1)
  have hpar := from_cubeCoordinates hzero
  have hne : cubeCoordinates x ≠ tbpCenter := by
    intro hcenter
    apply outside_local_of_domain p hd
    exact ⟨tbpCenter, fun i => by simp, by simpa only [hcenter] using hpar⟩
  have hq : cubeCoordinates x ∈ analyticCube p := by
    intro i
    have hc := centerBounds_mem i
    have hb := cubeCoordinates_mem hx i
    have hi := hh i
    have hlo : ((centerBounds i).2 : ℝ) - (analyticRadius p : ℝ) ≤ (chartBounds b i).1 := by
      exact_mod_cast hi.1
    have hhi : ((chartBounds b i).2 : ℝ) ≤ (centerBounds i).1 + (analyticRadius p : ℝ) := by
      exact_mod_cast hi.2
    apply abs_le.mpr
    exact ⟨by linarith only [hc.2,hb.1,hlo],by linarith only [hc.1,hb.2,hhi]⟩
  have ht := analyticCube_lt p hq hne
  rw [hpar] at ht
  exact ht

end FivePointEnergy.Tasks.G6.LocalNormalForm
