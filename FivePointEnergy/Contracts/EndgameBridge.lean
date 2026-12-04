module

public import FivePointEnergy.Contracts.SevenGroups
public import FivePointEnergy.Geometry.TBP
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Consequences of the G3 and G4 interfaces for global minimizers. -/

public section

namespace FivePointEnergy
namespace Contracts

/-- A configuration in the competing region that attains the global minimum is
fixed by the first symmetrization. -/
theorem symmetrize_eq_of_minimizes
    (symmetrization : Symmetrization) {s : ℝ} {p : Parameters}
    (hs : 12 ≤ s) (hp : p ∈ upsilon)
    (hmin : Minimizes (riesz s) (avatar p)) :
    symmetrize p = p := by
  obtain ⟨hvalid, _, _, hcompare⟩ := symmetrization p hp
  obtain ⟨hle, heq⟩ := hcompare s hs
  exact heq.mp (le_antisymm hle (hmin.2 _ hvalid))

/-- Critical II forces an axis-symmetric minimizer into the smaller square at an
exponent strictly above fifteen. -/
theorem critical_region_of_minimizes_axis
    (criticalII : CriticalII) {s x y : ℝ}
    (hs : s ∈ Set.Icc (13 : ℝ) sPlus)
    (hx : x ∈ broadInterval) (hy : y ∈ broadInterval)
    (hmin : Minimizes (riesz s) (avatar (axisParameters x y))) :
    15 < s ∧ x ∈ criticalInterval ∧ y ∈ criticalInterval := by
  have htbp : axisEnergy s x y ≤ energy (riesz s) tbp := hmin.2 tbp tbp_valid
  obtain ⟨hlow, hhigh⟩ := criticalII x hx y hy
  have hs15 : 15 < s := by
    by_contra! hle
    exact (not_lt_of_ge htbp) (hlow s ⟨hs.1, hle⟩)
  have hinside : ¬ (x ∉ criticalInterval ∨ y ∉ criticalInterval) := by
    intro hout
    exact (not_lt_of_ge htbp) (hhigh hout s ⟨hs15.le, hs.2⟩)
  exact ⟨hs15, not_not.mp (not_or.mp hinside).1, not_not.mp (not_or.mp hinside).2⟩

/-- A positive diagonal parameter gives four distinct projected points and the north pole. -/
theorem pyramid_valid_of_pos {t : ℝ} (ht : 0 < t) : Valid (pyramid t) := by
  change Valid (avatar (axisParameters t t))
  rw [valid_avatar_iff]
  intro i j heq
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | have h₀ := congrArg (fun p : Plane => p 0) heq
      have h₁ := congrArg (fun p : Plane => p 1) heq
      norm_num [axisParameters] at h₀ h₁
      linarith

/-- Critical I excludes unequal coordinates in the smaller square by comparison
with a valid pyramid. -/
theorem eq_of_minimizes_critical_axis
    (criticalI : CriticalI) {s x y : ℝ}
    (hs : s ∈ Set.Icc (14 : ℝ) 16)
    (hx : x ∈ criticalInterval) (hy : y ∈ criticalInterval)
    (hmin : Minimizes (riesz s) (avatar (axisParameters x y))) :
    x = y := by
  obtain ⟨hdiag, hstrict⟩ := criticalI s hs x hx y hy
  have hpositive : 0 < diagonalMap x y :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 55 / 64) hdiag.1
  have hle : axisEnergy s x y ≤ diagonalEnergy s (diagonalMap x y) :=
    hmin.2 _ (pyramid_valid_of_pos hpositive)
  by_contra hne
  exact (not_lt_of_ge hle) (hstrict hne)

/-- In the positive interval relevant to the competing region, a global minimizer
represented in that region is parametrized by the critical diagonal. -/
theorem diagonal_region_of_minimizes_on_upsilon
    (symmetrization : Symmetrization) (criticalI : CriticalI) (criticalII : CriticalII)
    {s : ℝ} {p : Parameters} (hs : s ∈ Set.Icc (13 : ℝ) sPlus)
    (hp : p ∈ upsilon) (hmin : Minimizes (riesz s) (avatar p)) :
    15 < s ∧ ∃ t ∈ criticalInterval, p = axisParameters t t := by
  have hs12 : 12 ≤ s := le_trans (by norm_num : (12 : ℝ) ≤ 13) hs.1
  have hfixed := symmetrize_eq_of_minimizes symmetrization hs12 hp hmin
  obtain ⟨_, ⟨x, hx, y, hy, hxy⟩, _, _⟩ := symmetrization p hp
  have hparam : p = axisParameters x y := hfixed.symm.trans hxy
  rw [hparam] at hmin
  obtain ⟨hs15, hx', hy'⟩ := critical_region_of_minimizes_axis criticalII hs hx hy hmin
  have hs14 : (14 : ℝ) ≤ s := le_trans (by norm_num : (14 : ℝ) ≤ 15) hs15.le
  have hs16 : s ≤ 16 := le_trans hs.2 (by norm_num [sPlus])
  have hdiag := eq_of_minimizes_critical_axis criticalI ⟨hs14, hs16⟩ hx' hy' hmin
  exact ⟨hs15, x, hx', hdiag.symm ▸ hparam⟩

end Contracts
end FivePointEnergy