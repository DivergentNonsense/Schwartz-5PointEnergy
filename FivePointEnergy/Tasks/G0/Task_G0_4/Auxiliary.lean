module

public import FivePointEnergy.TaskStatements.G0
public import FivePointEnergy.Prerequisites.TumanovInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # G0-4: the auxiliary global comparisons (Schwartz v4, Corollary 3.13)

The `AuxiliaryComparisons` part of `TaskStatements.G0.G0_4`, from the containment theorem, the
local analysis, the calculation and Tumanov's `G₂` minimum.

* `G₄`, `G₅^♭`, `G₆`: a configuration with energy at most that of the bipyramid has a
  representative `p ∈ Ω` (`Containment`). The center gives the bipyramid itself, `p ∈ Ω₀` is
  covered by `LocalStrict` and `p ∈ Ω \ Ω₀` by `Calculation`, as in `Contracts.g4_global_strict`.
* `G₅ = G₅^♭ + 25 G₁`, and `G₁` is minimized by the bipyramid (`energy_G1_tbp_le`).
* `G₁₀^♯` without a representative in `Υ`: the representative lies in `Ω \ Υ`, covered by
  `LocalStrict` and by `Calculation` on `Ω \ (Ω₀ ∪ Υ)`.
* `G₁₀^♯♯`: a representative in `Υ` is covered by its own `Calculation`. Otherwise
  `G₁₀^♯♯ = G₁₀^♯ + 15 G₅ + 34 G₂` combines the strict `G₁₀^♯` comparison at the representative,
  the global `G₅` comparison and the weak `G₂` comparison of `TumanovMinimum`.
-/

@[expose] public section

noncomputable section

namespace FivePointEnergy.Tasks.G0.Task_G0_4.Auxiliary

open FivePointEnergy.TaskStatements.G0 FivePointEnergy.Contracts

/-! ### Linear relations between the potentials -/

/-- The energy is linear in the potential. -/
theorem energy_add_mul {n : ℕ} (F H : ℝ → ℝ) (c : ℝ) (X : Config n) :
    energy (fun u => F u + c * H u) X = energy F X + c * energy H X := by
  simp only [energy, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- `G₅ = G₅^♭ + 25 G₁`. -/
theorem energy_g5 (X : Config 5) :
    energy Auxiliary.g5.potential X =
      energy Auxiliary.g5Flat.potential X + 25 * energy (G 1) X := by
  have h : Auxiliary.g5.potential = fun u => Auxiliary.g5Flat.potential u + 25 * G 1 u := by
    funext u
    simp only [Auxiliary.potential]
    ring
  rw [h, energy_add_mul]

/-- `G₁₀^♯♯ = G₁₀^♯ + 15 G₅ + 34 G₂`. -/
theorem energy_g10SharpSharp (X : Config 5) :
    energy Auxiliary.g10SharpSharp.potential X = energy Auxiliary.g10Sharp.potential X +
      15 * energy Auxiliary.g5.potential X + 34 * energy (G 2) X := by
  have h : Auxiliary.g10SharpSharp.potential = fun u =>
      (fun v => Auxiliary.g10Sharp.potential v + 15 * Auxiliary.g5.potential v) u +
        34 * G 2 u := by
    funext u
    simp only [Auxiliary.potential]
    ring
  rw [h, energy_add_mul, energy_add_mul]

/-! ### Comparisons through the representatives in `Ω` -/

/-- A representative of a configuration that is not congruent to the bipyramid is not the
center. -/
theorem ne_center {X : Config 5} {p : Parameters} (hnot : ¬ Congruent X tbp)
    (hcong : Congruent X (avatar p)) : p ≠ fromCoordinates tbpCenter := by
  rintro rfl
  rw [avatar_tbpCenter] at hcong
  exact hnot hcong

/-- Transfer a strict comparison at a representative to the configuration. -/
theorem lt_of_rep {F : ℝ → ℝ} {X : Config 5} {p : Parameters} (hcong : Congruent X (avatar p))
    (h : energy F tbp < avatarEnergy F p) : energy F tbp < energy F X := by
  rw [avatarEnergy, ← energy_congruent F hcong] at h
  exact h

/-- A potential is globally strict when it beats the bipyramid at every representative in `Ω`
off the center. -/
theorem globalStrict_of_reps (a : Auxiliary) (hC : Containment)
    (hrep : ∀ p ∈ omega, p ≠ fromCoordinates tbpCenter →
      energy a.potential tbp < avatarEnergy a.potential p) :
    GlobalStrict a.potential := by
  intro X hX hnot
  by_contra h
  push Not at h
  obtain ⟨p, hp, hcong⟩ := hC a X hX h
  exact (not_lt_of_ge h) (lt_of_rep hcong (hrep p hp (ne_center hnot hcong)))

/-- The representatives of `G₄`, `G₅^♭` and `G₆`. -/
theorem reps_of_domain (a : Auxiliary) (ha : CalculationDomain a = omega \ omega0)
    (hL : LocalAnalysis) (hK : Calculation) :
    ∀ p ∈ omega, p ≠ fromCoordinates tbpCenter →
      energy a.potential tbp < avatarEnergy a.potential p := by
  intro p hp hpne
  by_cases h0 : p ∈ omega0
  · exact hL a p h0 hpne
  · exact hK a p (by rw [ha]; exact ⟨hp, h0⟩)

/-- The representatives of `G₁₀^♯` outside `Υ`. -/
theorem sharp_rep (hL : LocalAnalysis) (hK : Calculation) {p : Parameters} (hp : p ∈ omega)
    (hpu : p ∉ upsilon) (hpne : p ≠ fromCoordinates tbpCenter) :
    energy Auxiliary.g10Sharp.potential tbp < avatarEnergy Auxiliary.g10Sharp.potential p := by
  by_cases h0 : p ∈ omega0
  · exact hL .g10Sharp p h0 hpne
  · exact hK .g10Sharp p ⟨hp, fun h => h.elim h0 hpu⟩

theorem g5_strict (h5 : GlobalStrict Auxiliary.g5Flat.potential) :
    GlobalStrict Auxiliary.g5.potential := by
  intro X hX hnot
  rw [energy_g5, energy_g5]
  have h1 := h5 X hX hnot
  have h2 := energy_G1_tbp_le X
  linarith

theorem sharpOutside (hC : Containment) (hL : LocalAnalysis) (hK : Calculation) :
    SharpOutsideStrict := by
  intro X hX hnot hup
  by_contra h
  push Not at h
  obtain ⟨p, hp, hcong⟩ := hC .g10Sharp X hX h
  have hpu : p ∉ upsilon := fun hpu => hup ⟨p, hpu, hcong⟩
  exact (not_lt_of_ge h)
    (lt_of_rep hcong (sharp_rep hL hK hp hpu (ne_center hnot hcong)))

theorem g10SharpSharp_strict (hC : Containment) (hL : LocalAnalysis) (hK : Calculation)
    (hT : TumanovMinimum) (h5 : GlobalStrict Auxiliary.g5.potential) :
    GlobalStrict Auxiliary.g10SharpSharp.potential := by
  intro X hX hnot
  by_contra h
  push Not at h
  obtain ⟨p, hp, hcong⟩ := hC .g10SharpSharp X hX h
  by_cases hpu : p ∈ upsilon
  · exact (not_lt_of_ge h) (lt_of_rep hcong (hK .g10SharpSharp p hpu))
  · have hs := lt_of_rep hcong (sharp_rep hL hK hp hpu (ne_center hnot hcong))
    have h5X := h5 X hX hnot
    have h2X := (hT X).1
    rw [energy_g10SharpSharp, energy_g10SharpSharp] at h
    linarith

/-! ### The auxiliary comparisons -/

/-- Corollary 3.13: the six auxiliary comparisons used in the phase assembly. -/
theorem auxiliaryComparisons (hC : Containment) (hL : LocalAnalysis) (hK : Calculation)
    (hT : TumanovMinimum) : AuxiliaryComparisons := by
  have g5Flat := globalStrict_of_reps .g5Flat hC (reps_of_domain .g5Flat rfl hL hK)
  have g5 := g5_strict g5Flat
  exact ⟨globalStrict_of_reps .g4 hC (reps_of_domain .g4 rfl hL hK), g5Flat, g5,
    globalStrict_of_reps .g6 hC (reps_of_domain .g6 rfl hL hK), sharpOutside hC hL hK,
    g10SharpSharp_strict hC hL hK hT g5⟩

/-- The auxiliary comparisons from the typed phase inputs. -/
theorem auxiliaryComparisons_of_inputs (inputs : PhaseInputs) : AuxiliaryComparisons :=
  auxiliaryComparisons inputs.containment inputs.localAnalysis inputs.calculation
    inputs.tumanov

end FivePointEnergy.Tasks.G0.Task_G0_4.Auxiliary
