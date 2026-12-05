module

public import FivePointEnergy.TaskStatements.G0
public import FivePointEnergy.TaskStatements.G1
public import FivePointEnergy.TaskStatements.G2
public import FivePointEnergy.TaskStatements.G6
import Lean.Elab.Tactic.Omega

/-! # G0-N-A: conditional assembly of the minimizing cases

From the six stated upstream interfaces, `assemble` proves the public `G0_N_A`
statement. The cubic comparison joins containment in Ω*, local strictness in Ω₀,
and the calculation on Ω* \ Ω₀. The negative exponent case uses the cubic and
quintic strict comparisons through `G1_N.compare`.

Reference: Richard Evan Schwartz, Divide and Conquer: A Distributed Approach to
Five Point Energy Minimization, arXiv:2301.05090v4 (2026), §3.7, Theorems 3.14–3.15.
-/

@[expose] public section

noncomputable section

namespace FivePointEnergy.Tasks.G0.Task_G0_N_A.Assembly

open FivePointEnergy.Contracts
open FivePointEnergy.TaskStatements.G0
open FivePointEnergy.TaskStatements.G1
open FivePointEnergy.TaskStatements.G2
open FivePointEnergy.TaskStatements.G6

/-- Strict comparison away from the TBP determines every minimizing configuration. -/
theorem minimizes_iff_of_globalStrict {F : ℝ → ℝ} (hstrict : GlobalStrict F)
    (X : Config 5) : Minimizes F X ↔ Congruent X tbp := by
  constructor
  · intro hmin
    by_contra hnot
    exact (not_lt_of_ge (hmin.2 tbp tbp_valid)) (hstrict X hmin.1 hnot)
  · intro hcong
    refine ⟨(valid_congruent hcong).mpr tbp_valid, ?_⟩
    intro Y hY
    rw [energy_congruent F hcong]
    by_cases hYcong : Congruent Y tbp
    · rw [energy_congruent F hYcong]
    · exact (hstrict Y hY hYcong).le

/-- Equality at the TBP energy is equivalent to congruence for every valid configuration. -/
theorem energy_eq_iff_of_globalStrict {F : ℝ → ℝ} (hstrict : GlobalStrict F)
    (X : Config 5) (hX : Valid X) :
    energy F X = energy F tbp ↔ Congruent X tbp := by
  constructor
  · intro heq
    by_contra hnot
    have hlt := hstrict X hX hnot
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  · exact energy_congruent F

/-- The cubic containment, local, and complementary-domain statements give global strictness. -/
theorem cubic_globalStrict (hC : G0_N) (hL : G2_N)
    (hK : FullDomainComparison .g3) : GlobalStrict (G 3) := by
  intro X hX hnot
  by_contra! hle
  obtain ⟨p, hp, hcong⟩ := hC X hX hle
  have hpne : p ≠ fromCoordinates tbpCenter := by
    intro heq
    apply hnot
    rw [heq, avatar_tbpCenter] at hcong
    exact hcong
  have hrep : energy (G 3) tbp < avatarEnergy (G 3) p := by
    by_cases hlocal : p ∈ omega0
    · exact hL p hlocal hpne
    · exact hK p ⟨hp, hlocal⟩
  change energy (G 3) tbp < energy (G 3) (avatar p) at hrep
  rw [← energy_congruent (G 3) hcong] at hrep
  exact (not_lt_of_ge hle) hrep

/-- The cubic minimizing configurations are exactly the congruent copies of the TBP. -/
theorem cubic_minimizes_iff (hC : G0_N) (hL : G2_N)
    (hK : FullDomainComparison .g3) (X : Config 5) :
    Minimizes (G 3) X ↔ Congruent X tbp :=
  minimizes_iff_of_globalStrict (cubic_globalStrict hC hL hK) X

/-- Tumanov's weak comparison and equality criterion supply strict quadratic comparison. -/
private theorem quadratic_globalStrict (hT : TumanovMinimum) : GlobalStrict (G 2) := by
  intro X _ hnot
  exact lt_of_le_of_ne (hT X).1 (fun heq => hnot ((hT X).2.mp heq))

/-- The five integer potentials retain the actual configuration quantifiers of the task. -/
theorem auxiliary_minimizes_iff (h3 : GlobalStrict (G 3))
    (hT : TumanovMinimum) (hA : AuxiliaryComparisons) :
    ∀ k : ℕ, 2 ≤ k → k ≤ 6 → ∀ X : Config 5,
      Minimizes (G k) X ↔ Congruent X tbp := by
  intro k hklo hkhi X
  have hk : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact minimizes_iff_of_globalStrict (quadratic_globalStrict hT) X
  · exact minimizes_iff_of_globalStrict h3 X
  · exact minimizes_iff_of_globalStrict hA.g4 X
  · exact minimizes_iff_of_globalStrict hA.g5 X
  · exact minimizes_iff_of_globalStrict hA.g6 X

/-- Special interpolation gives strict comparison throughout the open negative exponent range. -/
theorem negative_globalStrict (h3 : GlobalStrict (G 3))
    (h5 : GlobalStrict (G 5)) (hI : G1_N) (s : ℝ)
    (hs : s ∈ Set.Ioo (-2 : ℝ) 0) : GlobalStrict (riesz s) := by
  intro X hX hnot
  exact hI.compare s hs X hX (h3 X hX hnot) (h5 X hX hnot)

/-- The negative-exponent minimizing configurations are the congruent copies of the TBP. -/
theorem negative_minimizes_iff (h3 : GlobalStrict (G 3))
    (h5 : GlobalStrict (G 5)) (hI : G1_N) :
    ∀ s ∈ Set.Ioo (-2 : ℝ) 0, ∀ X : Config 5,
      Minimizes (riesz s) X ↔ Congruent X tbp := by
  intro s hs X
  exact minimizes_iff_of_globalStrict (negative_globalStrict h3 h5 hI s hs) X

/-- Assemble the public task statement from its six explicit upstream interfaces. -/
theorem assemble (hC : G0_N) (hL : G2_N) (hK : FullDomainComparison .g3)
    (hI : G1_N) (hT : TumanovMinimum) (hA : AuxiliaryComparisons) : G0_N_A := by
  have h3 := cubic_globalStrict hC hL hK
  exact ⟨negative_minimizes_iff h3 hA.g5 hI, auxiliary_minimizes_iff h3 hT hA⟩

end FivePointEnergy.Tasks.G0.Task_G0_N_A.Assembly
