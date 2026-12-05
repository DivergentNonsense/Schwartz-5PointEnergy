module

public import FivePointEnergy.Tasks.G6.Task_G6_4
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Remove portions of a closed box that violate the normalized chart coordinates. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.OmegaClip

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

def clipRect (r : Rect) (cap lo hi : ℚ) : Rect :=
  ⟨max r.xlo (-cap), min r.xhi cap, max r.ylo lo, min r.yhi hi⟩

/-- Intersect the three squares with the axis coordinate bounds and ordered heights. -/
def clip (b : Block) : Block :=
  let cap := (b 0).xhi
  ![b 0,
    clipRect (b 1) cap (-cap) (min cap (min (b 2).yhi (b 3).yhi)),
    clipRect (b 2) cap (max 0 (b 1).ylo) (min cap (b 3).yhi),
    clipRect (b 3) cap (max 0 (max (b 1).ylo (b 2).ylo)) cap]

private theorem clipRect_mem {r : Rect} {u : ℝ × ℝ} {cap lo hi : ℚ}
    (h : r.Contains u) (hx : -(cap : ℝ) ≤ u.1 ∧ u.1 ≤ cap)
    (hy₀ : (lo : ℝ) ≤ u.2) (hy₁ : u.2 ≤ (hi : ℝ)) : (clipRect r cap lo hi).Contains u := by
  simp only [clipRect, Rect.Contains, Rat.cast_max, Rat.cast_min, Rat.cast_neg]
  exact ⟨max_le h.1 hx.1, le_min h.2.1 hx.2, max_le h.2.2.1 hy₀, le_min h.2.2.2 hy₁⟩

theorem contains {x : Configuration} {b : Block} (hx : Contains b x)
    (hd : parametersOf x ∈ omegaStar) : Contains (clip b) x := by
  obtain ⟨_, hnorm, h12, h23, h2, hpos, _, hzero⟩ := hd
  have heq : ‖parametersOf x 0‖ = parametersOf x 0 0 := by
    apply (sq_eq_sq₀ (norm_nonneg _) hpos.le).mp
    rw [plane_norm_sq, hzero]
    ring
  have hn (j : Fin 3) (k : Fin 2) :
      -(↑(b 0).xhi : ℝ) ≤ parametersOf x j.succ k ∧ parametersOf x j.succ k ≤ (b 0).xhi := by
    have hp := PiLp.norm_apply_le (parametersOf x j.succ) k
    rw [Real.norm_eq_abs] at hp
    exact abs_le.mp (hp.trans ((hnorm j).1.trans (heq ▸ (hx 0).2.1)))
  have hh1 : (x 1).2 ≤ (x 2).2 := h12
  have hh2 : (x 2).2 ≤ (x 3).2 := h23
  have hz : 0 ≤ (x 2).2 := h2
  intro i
  fin_cases i
  · exact hx 0
  · apply clipRect_mem (hx 1) (hn 0 0)
    · rw [Rat.cast_neg]
      exact (hn 0 1).1
    · simp only [Rat.cast_min]
      exact le_min (hn 0 1).2 (le_min (hh1.trans (hx 2).2.2.2) ((hh1.trans hh2).trans (hx 3).2.2.2))
  · apply clipRect_mem (hx 2) (hn 1 0)
    · simp only [Rat.cast_max, Rat.cast_zero]
      exact max_le hz ((hx 1).2.2.1.trans hh1)
    · simp only [Rat.cast_min]
      exact le_min (hn 1 1).2 (hh2.trans (hx 3).2.2.2)
  · apply clipRect_mem (hx 3) (hn 2 0)
    · simp only [Rat.cast_max, Rat.cast_zero]
      exact max_le (hz.trans hh2) (max_le ((hx 1).2.2.1.trans (hh1.trans hh2)) ((hx 2).2.2.1.trans hh2))
    · exact (hn 2 1).2

/-- A comparison on the clipped box proves the comparison on the original box. -/
theorem strictOnBlock {p : PotentialId} {b : Block} (h : StrictOnBlock p (clip b)) :
    StrictOnBlock p b := by
  intro x hx hd
  exact h x (contains hx (Task_G6_4.domain_subset_omegaStar p hd)) hd

end FivePointEnergy.Tasks.G6.OmegaClip
