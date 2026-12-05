module

public import FivePointEnergy.TaskStatements.G0
import FivePointEnergy.Tasks.G0.Task_G0_1
import FivePointEnergy.Tasks.G0.Task_G0_2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # G0-N: the enlarged containment for the cubic potential

Schwartz v4 §3.7, the containment argument before Theorem 3.15. Delivery for
`FivePointEnergy.Tasks.G0.Task_G0_N.proof`, target path `FivePointEnergy/Tasks/G0/Task_G0_N.lean`.

Let `X` be valid with `E_{G₃}(X) ≤ E_{G₃}(T) = 51`. The normalization of G0-2 gives a
normalized `p` with `X ≅ avatar p`. Membership in `omegaStar` needs two more bounds: the last
three chart points have norm `< 3/2`, and the first coordinate is at most `4`.

Split the energy of `avatar p` into the six pairs among the four chart points and the four
north-pole chords (`Task_G0_2.energy_split`).

* By the four-point bound of G0-1 with `k = 3`, the six pairs carry at least
  `6 (4/3)³ = 128/9`.
* A chart point of norm `ρ` contributes the north-pole term `(4ρ²/(1 + ρ²))³ ≥ 0`. This term is
  increasing in `ρ`. It equals `(36/13)³` at `ρ = 3/2` and `(64/17)³` at `ρ = 4`.

If `p₀₁ = ‖p₀‖ > 4`, the first north-pole term alone exceeds `(64/17)³ = 262144/4913 > 51`. If
`‖pⱼ‖ ≥ 3/2` for some `j ≥ 1`, then also `‖p₀‖ ≥ 3/2`. The two north-pole terms and the four-point
bound then give at least `2 (36/13)³ + 128/9 = 1121024/19773 > 51`. This case includes the
boundary `3/2`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FivePointEnergy.Tasks.G0.Task_G0_N

open FivePointEnergy FivePointEnergy.TaskStatements.G0

theorem energy_G3_tbp : energy (G 3) tbp = 51 := by
  rw [energy_tbp]
  norm_num [G]

/-- The six pairs among the four chart points carry at least `128/9`. -/
theorem chart_pairs_ge (p : Fin 4 → Plane) :
    128 / 9 ≤ ∑ i : Fin 4, ∑ j : Fin 4,
      if i < j then G 3 (chordSq (avatar p i.castSucc) (avatar p j.castSucc)) else 0 := by
  have h := Task_G0_1.proof.fourPointLower 3 (fun i => avatar p i.castSucc) (by norm_num)
  have hc : (6 : ℝ) * (4 / 3) ^ 3 = 128 / 9 := by norm_num
  rw [hc] at h
  exact h

theorem pole_term_nonneg (b : Plane) : 0 ≤ G 3 (4 / (1 + ‖b‖ ^ 2)) := by
  have h1 : (1 : ℝ) ≤ 1 + ‖b‖ ^ 2 := by nlinarith [sq_nonneg ‖b‖]
  have h4 : 4 / (1 + ‖b‖ ^ 2) ≤ 4 := div_le_self (by norm_num) h1
  have hw : 0 ≤ 4 - 4 / (1 + ‖b‖ ^ 2) := by linarith
  unfold G
  positivity

/-- The north-pole term of `G₃` increases with the chart norm. -/
theorem pole_term_mono {b : Plane} {t : ℝ} (ht : 0 ≤ t) (hb : t ≤ ‖b‖) :
    G 3 (4 / (1 + t ^ 2)) ≤ G 3 (4 / (1 + ‖b‖ ^ 2)) := by
  have hle := Task_G0_2.pole_le_of_norm ht hb
  have h1 : (1 : ℝ) ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
  have h4 : 4 / (1 + t ^ 2) ≤ 4 := div_le_self (by norm_num) h1
  unfold G
  exact pow_le_pow_left₀ (by linarith) (by linarith) 3

theorem pole_term_three_halves : G 3 (4 / (1 + (3 / 2 : ℝ) ^ 2)) = 46656 / 2197 := by
  norm_num [G]

theorem pole_term_four : G 3 (4 / (1 + (4 : ℝ) ^ 2)) = 262144 / 4913 := by
  norm_num [G]

/-- G0-N: every valid configuration with `E_{G₃}(X) ≤ 51` has a representative in `Ω*`. -/
theorem proof : G0_N := by
  intro X hX hE
  obtain ⟨p, ⟨heven, hle, h12, h23, hmed, hpos, hp01⟩, hcong⟩ := Task_G0_2.normalize X hX
  have hE' : energy (G 3) (avatar p) ≤ 51 := by
    rw [← energy_congruent _ hcong, ← energy_G3_tbp]
    exact hE
  rw [Task_G0_2.energy_split] at hE'
  have hpole : ∀ i : Fin 4, chordSq (avatar p i.castSucc) (avatar p (Fin.last 4)) =
      4 / (1 + ‖p i‖ ^ 2) := by
    intro i
    rw [avatar_castSucc, avatar_last, chordSq_inverseStereo_northPole]
  simp only [hpole] at hE'
  have hfour := chart_pairs_ge p
  have hnn : ∀ i, 0 ≤ G 3 (4 / (1 + ‖p i‖ ^ 2)) := fun i => pole_term_nonneg (p i)
  have hsplit : ∀ j : Fin 3, G 3 (4 / (1 + ‖p 0‖ ^ 2)) + G 3 (4 / (1 + ‖p j.succ‖ ^ 2)) ≤
      ∑ i : Fin 4, G 3 (4 / (1 + ‖p i‖ ^ 2)) := by
    intro j
    rw [Fin.sum_univ_succ]
    have := Finset.single_le_sum (f := fun k : Fin 3 => G 3 (4 / (1 + ‖p k.succ‖ ^ 2)))
      (fun k _ => hnn k.succ) (Finset.mem_univ j)
    linarith
  refine ⟨p, ⟨heven, fun j => ⟨hle j, ?_⟩, h12, h23, hmed, hpos, ?_, hp01⟩, hcong⟩
  · by_contra hj
    rw [not_lt] at hj
    have h0 : (3 / 2 : ℝ) ≤ ‖p 0‖ := le_trans hj (hle j)
    have a0 := pole_term_mono (by norm_num) h0
    have aj := pole_term_mono (by norm_num) hj
    rw [pole_term_three_halves] at a0 aj
    have := hsplit j
    linarith
  · by_contra h4
    rw [not_le] at h4
    have hnorm0 : ‖p 0‖ = p 0 0 := by
      have h : ‖p 0‖ ^ 2 = p 0 0 ^ 2 := by
        rw [plane_norm_sq, hp01]
        ring
      exact (pow_left_inj₀ (norm_nonneg _) hpos.le two_ne_zero).mp h
    have h0 : (4 : ℝ) ≤ ‖p 0‖ := by
      rw [hnorm0]
      exact h4.le
    have a0 := pole_term_mono (by norm_num) h0
    rw [pole_term_four] at a0
    have := hsplit 0
    have h1 := hnn (Fin.succ 0)
    linarith

end FivePointEnergy.Tasks.G0.Task_G0_N
