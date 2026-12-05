module

public import FivePointEnergy.TaskStatements.G3
public import FivePointEnergy.Tasks.G3.Task_G3_1
public import FivePointEnergy.Tasks.G3.Task_G3_2
public import FivePointEnergy.Tasks.G3.Task_G3_3
public import FivePointEnergy.Tasks.G3.Task_G3_4
public import FivePointEnergy.Tasks.G3.Task_G3_6
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # G3-5: the first symmetrization and its equality case (Schwartz v4, Theorem 3.7, §6)

Delivery for `FivePointEnergy.Tasks.G3.Task_G3_5.proof`, target path
`FivePointEnergy/Tasks/G3/Task_G3_5.lean`. The assembly `proof_of_stages` keeps the registered
conditional signature `G3_1 → G3_2 → G3_3 → G3_4 → G3_6 → G3_5`, and `proof` plugs in the
deliveries of G3-1, G3-2, G3-3, G3-4 and G3-6.

* Validity, the interval representative and the fixed points come from G3-1. The two radius
  intervals `[416/512, 498/512]` and `[348/512, 465/512]` lie in `broadInterval = [43/64, 1]`.
* The ten unordered pairs split into the triples `{02, 04, 24}`, `{13, 14, 34}` and the four
  cross chords `01, 03, 21, 23` (`avatarEnergy_split`). G3-2 compares the two triples of `p` and
  `symmetrize p`.
* Along `symmetrize = verticalStep ∘ horizontalStep ∘ rotateAvatar` the rotation keeps every
  chord, G3-3 compares the cross chords grouped as `{10, 12}, {30, 32}`, and G3-4 or G3-6
  compares them grouped as `{01, 03}, {21, 23}`, by the sign of the offset `p 1 1 + p 3 1`.
  Both need a nonnegative height. For a negative height the configuration is reflected in the
  horizontal axis with the labels `1` and `3` exchanged (`reflect`): it stays in
  `horizontalBox`, has the same vertical image and the same four cross chords.
* All three differences are nonpositive. Equal total energy forces equality in both triples,
  and the joint criterion of G3-2 gives `symmetrize p = p`.
-/

@[expose] public section

noncomputable section

namespace FivePointEnergy.Tasks.G3.Task_G3_5

open FivePointEnergy.TaskStatements.G3 FivePointEnergy.Contracts

/-! ### The ten pairs -/

theorem avatar_zero (p : Parameters) : avatar p 0 = inverseStereo (p 0) := avatar_castSucc p 0

theorem avatar_one (p : Parameters) : avatar p 1 = inverseStereo (p 1) := avatar_castSucc p 1

theorem avatar_two (p : Parameters) : avatar p 2 = inverseStereo (p 2) := avatar_castSucc p 2

theorem avatar_three (p : Parameters) : avatar p 3 = inverseStereo (p 3) := avatar_castSucc p 3

theorem pairEnergy_comm (s : ℝ) (p : Parameters) (i j : Fin 5) :
    pairEnergy s p i j = pairEnergy s p j i := by
  rw [pairEnergy, pairEnergy, chordSq_comm]

/-- The four cross chords `01, 03, 21, 23`. -/
def crossSum (s : ℝ) (p : Parameters) : ℝ := crossEnergy s p 0 1 3 + crossEnergy s p 2 1 3

/-- The same four chords grouped as in the horizontal step. -/
theorem crossSum_eq_horizontal (s : ℝ) (p : Parameters) :
    crossSum s p = crossEnergy s p 1 0 2 + crossEnergy s p 3 0 2 := by
  simp only [crossSum, crossEnergy]
  rw [pairEnergy_comm s p 1 0, pairEnergy_comm s p 1 2, pairEnergy_comm s p 3 0,
    pairEnergy_comm s p 3 2]
  ring

/-- The ten unordered pairs are the two triples and the four cross chords. -/
theorem avatarEnergy_split (s : ℝ) (p : Parameters) :
    avatarEnergy (riesz s) p = tripleEnergy s p 0 2 + tripleEnergy s p 1 3 + crossSum s p := by
  rw [crossSum, crossEnergy, crossEnergy, pairEnergy_comm s p 2 1]
  simp [avatarEnergy, energy, Fin.sum_univ_five, tripleEnergy, pairEnergy]
  ring

/-! ### Rotation and reflection -/

theorem crossSum_rotate (h1 : G3_1) {p : Parameters} (hp : p ∈ upsilon) (s : ℝ) :
    crossSum s (rotateAvatar p) = crossSum s p := by
  simp only [crossSum, crossEnergy, pairEnergy, h1.rotation_preserves_chords p hp]

/-- Reflection in the horizontal axis, with the labels `1` and `3` exchanged. -/
def reflect (p : Parameters) : Parameters :=
  ![plane (p 0 0) (-p 0 1), plane (p 3 0) (-p 3 1), plane (p 2 0) (-p 2 1),
    plane (p 1 0) (-p 1 1)]

theorem chordSq_reflect (a b : Plane) :
    chordSq (inverseStereo (plane (a 0) (-a 1))) (inverseStereo (plane (b 0) (-b 1))) =
      chordSq (inverseStereo a) (inverseStereo b) := by
  rw [chordSq_inverseStereo, chordSq_inverseStereo, dist_eq_norm, dist_eq_norm,
    plane_sub_norm_sq, plane_sub_norm_sq, plane_norm_sq, plane_norm_sq, plane_norm_sq,
    plane_norm_sq]
  simp only [plane_zero, plane_one]
  ring

theorem crossSum_reflect (s : ℝ) (p : Parameters) : crossSum s (reflect p) = crossSum s p := by
  simp only [crossSum, crossEnergy, pairEnergy, avatar_zero, avatar_one, avatar_two,
    avatar_three]
  simp only [reflect, Matrix.cons_val]
  rw [chordSq_reflect, chordSq_reflect, chordSq_reflect, chordSq_reflect]
  ring

theorem verticalStep_reflect (p : Parameters) : verticalStep (reflect p) = verticalStep p := by
  simp only [verticalStep, reflect, Matrix.cons_val, plane_zero, plane_one]
  congr 1
  ring

theorem reflect_mem {p : Parameters} (hp : p ∈ horizontalBox) : reflect p ∈ horizontalBox := by
  obtain ⟨x, h, l, u, hx, hh, hl, hu, rfl⟩ := hp
  simp only [Set.mem_Icc] at hh hl hu
  refine ⟨x, -h, -u, -l, hx, ?_, ?_, ?_, ?_⟩
  · simp only [Set.mem_Icc]
    constructor <;> linarith
  · simp only [Set.mem_Icc]
    constructor <;> linarith
  · simp only [Set.mem_Icc]
    constructor <;> linarith
  · funext i
    fin_cases i <;> simp [reflect]

/-! ### The cross chords along the three steps -/

/-- The vertical step does not increase the four cross chords. -/
theorem crossSum_vertical_le (h4 : G3_4) (h6 : G3_6) {q : Parameters} (hq : q ∈ horizontalBox)
    {s : ℝ} (hs : 12 ≤ s) : crossSum s (verticalStep q) ≤ crossSum s q := by
  have key : ∀ q ∈ horizontalBox, 0 ≤ q 0 1 → crossSum s (verticalStep q) ≤ crossSum s q := by
    intro q hq hh
    rcases le_total 0 (q 1 1 + q 3 1) with hσ | hσ
    · obtain ⟨a, b⟩ := h4 q hq hh hσ s (by linarith)
      simp only [crossSum]
      linarith
    · obtain ⟨a, b⟩ := h6 q hq hh hσ s hs
      simp only [crossSum]
      linarith
  rcases le_total 0 (q 0 1) with hh | hh
  · exact key q hq hh
  · have hh' : 0 ≤ reflect q 0 1 := by
      simp only [reflect, Matrix.cons_val, plane_one]
      linarith
    have h := key (reflect q) (reflect_mem hq) hh'
    rwa [verticalStep_reflect, crossSum_reflect] at h

/-- The composite map does not increase the four cross chords. -/
theorem crossSum_le (h1 : G3_1) (h3 : G3_3) (h4 : G3_4) (h6 : G3_6) {p : Parameters}
    (hp : p ∈ upsilon) {s : ℝ} (hs : 12 ≤ s) : crossSum s (symmetrize p) ≤ crossSum s p := by
  have hr := h1.rotation_mem p hp
  have hq := h1.horizontal_mem _ hr
  have hhor : crossSum s (horizontalStep (rotateAvatar p)) ≤ crossSum s (rotateAvatar p) := by
    obtain ⟨a, b⟩ := h3 _ hr s (by linarith)
    rw [crossSum_eq_horizontal, crossSum_eq_horizontal]
    linarith
  have hver := crossSum_vertical_le h4 h6 hq hs
  rw [← h1.composition p hp]
  linarith [crossSum_rotate h1 hp s]

/-! ### The delivery -/

/-- Theorem 3.7 from the stages B1–B4 (registered conditional signature). -/
theorem proof_of_stages : G3_1 → G3_2 → G3_3 → G3_4 → G3_6 → G3_5 := by
  intro h1 h2 h3 h4 h6 p hp
  obtain ⟨x, hx, y, hy, hxy⟩ := h1.parameter_bounds p hp
  simp only [Set.mem_Icc] at hx hy
  refine ⟨(h1.steps_valid p hp).2.2.2, ⟨x, ?_, y, ?_, hxy⟩, h1.fixed p hp, fun s hs => ?_⟩
  · simp only [broadInterval, Set.mem_Icc]
    constructor <;> linarith
  · simp only [broadInterval, Set.mem_Icc]
    constructor <;> linarith
  obtain ⟨h02, h13, heq⟩ := h2 p hp s (by linarith)
  have hc := crossSum_le h1 h3 h4 h6 hp hs
  rw [avatarEnergy_split, avatarEnergy_split]
  refine ⟨by linarith, fun h => heq.mp ⟨by linarith, by linarith⟩, fun h => by rw [h]⟩

/-- G3-5: Theorem 3.7, with the stages G3-1, G3-2, G3-3, G3-4 and G3-6 plugged in. -/
theorem proof : G3_5 :=
  proof_of_stages Task_G3_1.proof Task_G3_2.proof Task_G3_3.proof Task_G3_4.proof Task_G3_6.proof

end FivePointEnergy.Tasks.G3.Task_G3_5
