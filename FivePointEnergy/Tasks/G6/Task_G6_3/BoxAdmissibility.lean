module

public import FivePointEnergy.TaskStatements.G6
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The Boolean guard for an energy leaf enforces exactly the real geometric
admissibility conditions of its closed block. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Task_G6_3.BoxAdmissibility

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

private theorem coordinate_iff (lo hi : ℚ) :
    ((-3 : ℚ) / 2 ≤ lo ∧ hi ≤ 3 / 2 ∧ 0 ≤ lo * hi) ↔
    ((-3 : ℝ) / 2 ≤ (lo : ℝ) ∧ (hi : ℝ) ≤ 3 / 2 ∧ 0 ≤ (lo : ℝ) * (hi : ℝ)) := by
  have hhalf : ((3 / 2 : ℚ) : ℝ) = 3 / 2 := by norm_num
  rw [← hhalf]
  constructor
  · rintro ⟨hlo, hhi, hsign⟩
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi, by exact_mod_cast hsign⟩
  · rintro ⟨hlo, hhi, hsign⟩
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi, by exact_mod_cast hsign⟩

/-- The executable rational guard is equivalent to admissibility after casting
the endpoints to the reals. This is only the geometric part of the energy leaf. -/
theorem energyBoxCheck_iff_admissible (b : Block) :
    energyBoxCheck b = true ↔ (contractBlock b).admissible := by
  unfold energyBoxCheck
  rw [decide_eq_true_eq]
  unfold FivePointEnergy.Contracts.Block.admissible
  constructor
  · rintro ⟨hord, hx0, hyl, hyh, hs⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i d
      fin_cases d
      · change ((b i).xlo : ℝ) ≤ ((b i).xhi : ℝ)
        exact_mod_cast (hord i).1
      · change ((b i).ylo : ℝ) ≤ ((b i).yhi : ℝ)
        exact_mod_cast (hord i).2
    · change 0 ≤ ((b 0).xlo : ℝ)
      exact_mod_cast hx0
    · change ((b 0).ylo : ℝ) = 0
      exact_mod_cast hyl
    · change ((b 0).yhi : ℝ) = 0
      exact_mod_cast hyh
    · intro j
      change ((b j.succ).xhi : ℝ) - (b j.succ).xlo =
        ((b j.succ).yhi : ℝ) - (b j.succ).ylo
      exact_mod_cast (hs j).1
    · intro j d
      fin_cases d
      · exact (coordinate_iff _ _).mp ⟨(hs j).2.1, (hs j).2.2.1, (hs j).2.2.2.1⟩
      · exact (coordinate_iff _ _).mp (hs j).2.2.2.2
  · rintro ⟨hord, hx0, hyl, hyh, hside, hs⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i
      constructor
      · exact_mod_cast (show ((b i).xlo : ℝ) ≤ ((b i).xhi : ℝ) from hord i 0)
      · exact_mod_cast (show ((b i).ylo : ℝ) ≤ ((b i).yhi : ℝ) from hord i 1)
    · exact_mod_cast (show 0 ≤ ((b 0).xlo : ℝ) from hx0)
    · exact_mod_cast (show ((b 0).ylo : ℝ) = 0 from hyl)
    · exact_mod_cast (show ((b 0).yhi : ℝ) = 0 from hyh)
    · intro j
      obtain ⟨hxl, hxh, hxs⟩ := (coordinate_iff (b j.succ).xlo (b j.succ).xhi).mpr (hs j 0)
      obtain ⟨hyl', hyh', hys⟩ := (coordinate_iff (b j.succ).ylo (b j.succ).yhi).mpr (hs j 1)
      refine ⟨?_, hxl, hxh, hxs, hyl', hyh', hys⟩
      exact_mod_cast (show ((b j.succ).xhi : ℝ) - (b j.succ).xlo =
        ((b j.succ).yhi : ℝ) - (b j.succ).ylo from hside j)

/-- An accepted rational reference leaf therefore supplies the geometric
conjunct of its margin specification, independently of the rounded arithmetic. -/
theorem admissible_of_referenceLeafCheckWithCushion
    (p : PotentialId) (b : Block) (safety : ℚ)
    (h : referenceLeafCheckWithCushion p b safety = true) :
    (contractBlock b).admissible := by
  unfold referenceLeafCheckWithCushion at h
  simp only [Bool.and_eq_true] at h
  exact (energyBoxCheck_iff_admissible b).mp h.1

end FivePointEnergy.Tasks.G6.Task_G6_3.BoxAdmissibility
