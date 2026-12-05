module

public import FivePointEnergy.Tasks.G6.Task_G6_4
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! Endpoint conditions placing all five vertices of a normalized avatar in
one of the three closed positive coordinate hemispheres. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.HemisphereBox

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

def gap (lo hi : ℚ) : ℚ := max 0 (max lo (-hi))

def radiusSq (r : Rect) : ℚ := gap r.xlo r.xhi ^ 2 + gap r.ylo r.yhi ^ 2

/-- The normalized first point lies on the positive horizontal axis. The three
other ordinates are ordered and all three radii are bounded by the first radius. -/
def check (b : Block) : Bool :=
  decide (0 ≤ (b 1).ylo ∨ (∀ j : Fin 3, 0 ≤ (b j.succ).xlo) ∨
    (∀ j : Fin 3, 1 ≤ radiusSq (b j.succ)))

private theorem gap_sq_le {lo hi : ℚ} {t : ℝ} (hl : (lo : ℝ) ≤ t) (hr : t ≤ (hi : ℝ)) :
    ((gap lo hi : ℚ) : ℝ)^2 ≤ t^2 := by
  have h : ((gap lo hi : ℚ) : ℝ) ≤ |t| := by
    simp only [gap, Rat.cast_max, Rat.cast_zero, Rat.cast_neg, max_le_iff]
    exact ⟨abs_nonneg _, hl.trans (le_abs_self _), (neg_le_neg hr).trans (neg_le_abs _)⟩
  have hg : (0 : ℝ) ≤ (gap lo hi : ℚ) := by exact_mod_cast (le_max_left 0 (max lo (-hi)))
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (add_nonneg (abs_nonneg t) hg), sq_abs t]

private theorem finite_of_coordinates {q : Parameters} {k : Fin 3}
    (h : ∀ j, 0 ≤ ((inverseStereo (q j) : E3) k)) :
    ∀ i, 0 ≤ (avatar q i : E3) k := by
  intro i
  induction i using Fin.lastCases with
  | last => rw [avatar_last, northPole_val]; fin_cases k <;> norm_num [SphericalGeometry.vec3, Matrix.cons_val_zero, Matrix.cons_val_succ]
  | cast j => simpa only [avatar_castSucc] using h j

/-- On the real target domain, a successful endpoint check witnesses a common
closed hemisphere, including the north pole and every boundary point. -/
theorem coordinates {p : PotentialId} {b : Block} {x : Configuration}
    (h : check b = true) (hx : Contains b x) (hd : parametersOf x ∈ p.domain) :
    ∃ k : Fin 3, ∀ i : Fin 5, 0 ≤ ((avatar (parametersOf x) i : E3) k) := by
  let q := parametersOf x
  obtain ⟨_, hr, h12, h23, _, h0, _, y0⟩ := Task_G6_4.domain_subset_omegaStar p hd
  rcases of_decide_eq_true h with hy | hh | hv
  · have h1 : 0 ≤ q 1 1 := le_trans (by exact_mod_cast hy) (hx 1).2.2.1
    have hq (j : Fin 4) : 0 ≤ q j 1 := by
      fin_cases j
      · exact y0.ge
      · exact h1
      · exact h1.trans h12
      · exact (h1.trans h12).trans h23
    refine ⟨1, finite_of_coordinates (q := q) (k := 1) ?_⟩
    intro j
    rw [inverseStereo_val, SphericalGeometry.vec3_one]
    exact div_nonneg (mul_nonneg (by norm_num) (hq j)) (by positivity)
  · have hq (j : Fin 4) : 0 ≤ q j 0 := by
      induction j using Fin.cases with
      | zero => exact h0.le
      | succ k => exact le_trans (by exact_mod_cast hh k) (hx k.succ).1
    refine ⟨0, finite_of_coordinates (q := q) (k := 0) ?_⟩
    intro j
    rw [inverseStereo_val, SphericalGeometry.vec3_zero]
    exact div_nonneg (mul_nonneg (by norm_num) (hq j)) (by positivity)
  · have hrest (j : Fin 3) : 1 ≤ ‖q j.succ‖ ^ 2 := by
      obtain ⟨a,b',c,d⟩ := hx j.succ
      have ht : (1 : ℝ) ≤ (radiusSq (b j.succ) : ℚ) := by exact_mod_cast hv j
      rw [radiusSq] at ht
      push_cast at ht
      rw [plane_norm_sq]
      exact ht.trans (add_le_add (gap_sq_le a b') (gap_sq_le c d))
    have hq (j : Fin 4) : 1 ≤ ‖q j‖ ^ 2 := by
      induction j using Fin.cases with
      | zero =>
        have hj : ‖q (0 : Fin 3).succ‖ ≤ ‖q 0‖ := (hr 0).1
        exact (hrest 0).trans (pow_le_pow_left₀ (norm_nonneg _) hj 2)
      | succ k => exact hrest k
    refine ⟨2, finite_of_coordinates (q := q) (k := 2) ?_⟩
    intro j
    rw [inverseStereo_val, SphericalGeometry.vec3_two]
    have hh : 2 / (1 + ‖q j‖ ^ 2) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hq j]
    linarith only [hh]

end FivePointEnergy.Tasks.G6.HemisphereBox
