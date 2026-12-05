module

public import FivePointEnergy.Tasks.G6.Task_G6_2.OmegaExclusion
import all FivePointEnergy.Tasks.G6.Task_G6_2.OmegaExclusion
import FivePointEnergy.Tasks.G6.Task_G6_4
import Mathlib.Tactic.NormNum

/-! Exclude closed rectangles from the normalized chart using vertex norm bounds. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.RectangularExclusion

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open Task_G6_2.OmegaExclusion (min_sq_le_sq sq_le_max_sq notMem_omegaStar_of_outsideOmega)

def signedEndpoints (b : Block) : Prop :=
  ∀ j : Fin 4, 0 ≤ (b j).xlo * (b j).xhi ∧ 0 ≤ (b j).ylo * (b j).yhi

instance (b : Block) : Decidable (signedEndpoints b) := by
  unfold signedEndpoints
  infer_instance

/-- Tests A–D only need vertex norm bounds, which also hold on the clipped rectangles. -/
def check (k : ℕ) (b : Block) : Bool :=
  decide (signedEndpoints b) && match k with
  | 5 => decide (parityFails b)
  | 6 => decide (∃ j : Fin 3, maxNormSq (b 0) < minNormSq (b j.succ))
  | 7 => decide (∃ j : Fin 3, 9/4 ≤ minNormSq (b j.succ))
  | 8 => decide ((b 2).yhi < 0 ∨ (b 3).yhi < (b 2).ylo ∨
      (b 2).yhi < (b 1).ylo ∨ (b 3).yhi < (b 1).ylo)
  | _ => false

theorem sound {p : PotentialId} {k : ℕ} {b : Block}
    (h : check k b = true) : StrictOnBlock p b := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hsign, hout⟩ := h
  have ho : outsideOmega b := by
    unfold outsideOmega
    split at hout
    · exact Or.inl (of_decide_eq_true hout)
    · exact Or.inr (Or.inl (of_decide_eq_true hout))
    · exact Or.inr (Or.inr (Or.inl (of_decide_eq_true hout)))
    · exact Or.inr (Or.inr (Or.inr (of_decide_eq_true hout)))
    · exact Bool.false_ne_true hout |>.elim
  intro x hx hd
  have hs (j : Fin 4) : (minNormSq (b j) : ℝ) ≤ ‖parametersOf x j‖ ^ 2 ∧
      ‖parametersOf x j‖ ^ 2 ≤ (maxNormSq (b j) : ℝ) := by
    obtain ⟨hxl, hxu, hyl, hyu⟩ := hx j
    obtain ⟨sx, sy⟩ := hsign j
    have sx' : (0 : ℝ) ≤ ((b j).xlo : ℝ) * ((b j).xhi : ℝ) := by exact_mod_cast sx
    have sy' : (0 : ℝ) ≤ ((b j).ylo : ℝ) * ((b j).yhi : ℝ) := by exact_mod_cast sy
    have hn : ‖parametersOf x j‖ ^ 2 = (x j).1 ^ 2 + (x j).2 ^ 2 := plane_norm_sq _
    rw [hn, minNormSq, maxNormSq]
    push_cast
    exact ⟨add_le_add (min_sq_le_sq hxl hxu sx') (min_sq_le_sq hyl hyu sy'),
      add_le_add (sq_le_max_sq hxl hxu) (sq_le_max_sq hyl hyu)⟩
  exact (notMem_omegaStar_of_outsideOmega hs
    (fun j => ⟨(hx j).2.2.1, (hx j).2.2.2⟩) ho (Task_G6_4.domain_subset_omegaStar p hd)).elim

end FivePointEnergy.Tasks.G6.RectangularExclusion
