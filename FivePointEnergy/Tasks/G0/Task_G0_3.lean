module

public import FivePointEnergy.TaskStatements.G0
public import FivePointEnergy.Prerequisites.TumanovInput
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
# G0-3: existence of positive-exponent minimizers (Schwartz v4 Theorem 1.1 / 2016 v3 §7.2)

Delivery for `FivePointEnergy.Tasks.G0.Task_G0_3.proof`, target path
`FivePointEnergy/Tasks/G0/Task_G0_3.lean`.

For every real `s > 0` there is a valid labelled configuration `X` with
`Minimizes (riesz s) X`: the Riesz energy `energy (riesz s)` attains its minimum over all valid
five-point configurations.

## Method (执行说明 G0-3)

Fix `s > 0` and put `refEnergy s = M = E_{R_s}(T) = 6·2^(-s/2) + 3·3^(-s/2) + 4^(-s/2) > 0`
and `cutoff s = η = M ^ (-(2/s)) > 0`, so that `η ^ (-s/2) = M`. On the closed subset
`separated η = {X | ∀ i < j, η ≤ chordSq (X i) (X j)}` of the compact space `(S²)⁵`:

1. `separated η` is closed (an intersection of the closed sets `{X | η ≤ chordSq (X i) (X j)}`),
   hence compact, and `tbp` belongs to it because its off-diagonal squared chord lengths are
   `2, 3, 4` and `η ≤ 2`.
2. Every member is valid (`chordSq (X i) (X j) ≥ η > 0` for `i < j`), and `energy (riesz s)` is
   continuous on `separated η` since every chord stays in `[η, ∞) ⊂ (0, ∞)`.
3. Take `X₀ ∈ separated η` minimizing there; then `E(X₀) ≤ E(tbp) = M`.
4. A valid `Y ∉ separated η` has some `i < j` with `0 < chordSq (Y i) (Y j) < η`; that term
   exceeds `η ^ (-s/2) = M` and all other terms are nonnegative, so `E(Y) > M ≥ E(X₀)`.

So `X₀` witnesses `Minimizes (riesz s) X₀`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FivePointEnergy.Tasks.G0.Task_G0_3

/-! ### The reference energy and the chord cutoff -/

/-- For a positive exponent the signed potential is the plain negative power. -/
theorem riesz_of_pos {s u : ℝ} (hs : 0 < s) : riesz s u = u ^ (-s / 2) := by
  unfold riesz
  rw [ite_eq_left hs]

/-- The Riesz energy of the triangular bipyramid in terms of the power function. -/
theorem energy_riesz_tbp (s : ℝ) (hs : 0 < s) :
    energy (riesz s) tbp = 6 * 2 ^ (-s / 2) + 3 * 3 ^ (-s / 2) + 4 ^ (-s / 2) := by
  rw [energy_tbp]
  simp only [riesz_of_pos hs]

/-- `M = E_{R_s}(T)`, the Riesz energy of the triangular bipyramid. -/
def refEnergy (s : ℝ) : ℝ := energy (riesz s) tbp

/-- `η = M ^ (-(2/s))`: a squared chord length below it single-handedly exceeds `refEnergy s`. -/
def cutoff (s : ℝ) : ℝ := refEnergy s ^ (-(2 / s))

theorem refEnergy_pos (s : ℝ) (hs : 0 < s) : 0 < refEnergy s := by
  rw [refEnergy, energy_riesz_tbp s hs]
  have h2 : (0 : ℝ) < 2 ^ (-s / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have h3 : (0 : ℝ) < 3 ^ (-s / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have h4 : (0 : ℝ) < 4 ^ (-s / 2) := Real.rpow_pos_of_pos (by norm_num) _
  linarith

theorem cutoff_pos (s : ℝ) (hs : 0 < s) : 0 < cutoff s :=
  Real.rpow_pos_of_pos (refEnergy_pos s hs) _

theorem exponent_prod (s : ℝ) (hs : 0 < s) : (-s / 2) * (-(2 / s)) = 1 := by
  have hs0 : s ≠ 0 := ne_of_gt hs
  field_simp

/-- The cutoff is calibrated so that a chord at the cutoff has exactly the reference energy. -/
theorem cutoff_rpow (s : ℝ) (hs : 0 < s) : cutoff s ^ (-s / 2) = refEnergy s := by
  unfold cutoff
  rw [← Real.rpow_mul (refEnergy_pos s hs).le, mul_comm, exponent_prod s hs, Real.rpow_one]

/-- One chord of the bipyramid already gives the lower bound `2 ^ (-s / 2) ≤ M`. -/
theorem rpow_two_le_refEnergy (s : ℝ) (hs : 0 < s) : (2 : ℝ) ^ (-s / 2) ≤ refEnergy s := by
  rw [refEnergy, energy_riesz_tbp s hs]
  have h2 : (0 : ℝ) < 2 ^ (-s / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have h3 : (0 : ℝ) < 3 ^ (-s / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have h4 : (0 : ℝ) < 4 ^ (-s / 2) := Real.rpow_pos_of_pos (by norm_num) _
  linarith

/-- `η ≤ 2`, so the bipyramid lies in the separated set. -/
theorem cutoff_le_two (s : ℝ) (hs : 0 < s) : cutoff s ≤ 2 := by
  have h2p : (0 : ℝ) < 2 ^ (-s / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hneg : -(2 / s) ≤ 0 := neg_nonpos.mpr (div_nonneg (by norm_num) hs.le)
  calc
    cutoff s = refEnergy s ^ (-(2 / s)) := rfl
    _ ≤ ((2 : ℝ) ^ (-s / 2)) ^ (-(2 / s)) :=
      Real.rpow_le_rpow_of_nonpos h2p (rpow_two_le_refEnergy s hs) hneg
    _ = (2 : ℝ) ^ ((-s / 2) * (-(2 / s))) := (Real.rpow_mul (by norm_num) _ _).symm
    _ = 2 := by rw [exponent_prod s hs, Real.rpow_one]

/-! ### The separated set -/

/-- Configurations whose squared chord lengths are all at least `η`. -/
def separated (η : ℝ) : Set (Config 5) :=
  {X | ∀ i j : Fin 5, i < j → η ≤ chordSq (X i) (X j)}

theorem continuous_chordSq (i j : Fin 5) :
    Continuous (fun X : Config 5 => chordSq (X i) (X j)) := by
  unfold chordSq
  exact ((continuous_subtype_val.comp (continuous_apply i)).dist
    (continuous_subtype_val.comp (continuous_apply j))).pow 2

theorem isClosed_separated (η : ℝ) : IsClosed (separated η) := by
  have h : separated η = ⋂ (i : Fin 5), ⋂ (j : Fin 5),
      {X : Config 5 | i < j → η ≤ chordSq (X i) (X j)} := by
    ext X
    simp only [separated, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [h]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro j
  by_cases hij : i < j
  · have h2 : {X : Config 5 | i < j → η ≤ chordSq (X i) (X j)} =
        {X : Config 5 | η ≤ chordSq (X i) (X j)} := by
      ext X
      simp [hij]
    rw [h2]
    exact isClosed_le (f := fun _ : Config 5 => η) (g := fun X => chordSq (X i) (X j))
      continuous_const (continuous_chordSq i j)
  · have h2 : {X : Config 5 | i < j → η ≤ chordSq (X i) (X j)} =
        (Set.univ : Set (Config 5)) := by
      ext X
      simp [hij]
    rw [h2]
    exact isClosed_univ

theorem isCompact_separated (η : ℝ) : IsCompact (separated η) :=
  isCompact_univ.of_isClosed_subset (isClosed_separated η) (fun _ _ => Set.mem_univ _)

/-- Off-diagonal entries of the bipyramid chord table are at least `2`. -/
theorem tbpChords_two_le {i j : Fin 5} (h : i ≠ j) : 2 ≤ tbpChords i j := by
  have h' : 2 ≤ tbpChords i j ∨ i = j := by
    fin_cases i <;> fin_cases j <;> norm_num [tbpChords, Fin.last]
  rcases h' with h' | h'
  · exact h'
  · exact absurd h' h

theorem tbp_mem_separated (s : ℝ) (hs : 0 < s) : tbp ∈ separated (cutoff s) := by
  intro i j hij
  rw [tbp_chord_table]
  exact (cutoff_le_two s hs).trans (tbpChords_two_le (ne_of_lt hij))

theorem valid_of_mem_separated {η : ℝ} (hη : 0 < η) {X : Config 5} (hX : X ∈ separated η) :
    Valid X := by
  intro i j hij
  have h0 : chordSq (X i) (X j) = 0 := by rw [hij, chordSq_self]
  rcases lt_trichotomy i j with h | h | h
  · have hle := hX i j h
    rw [h0] at hle
    linarith
  · exact h
  · have hle := hX j i h
    rw [chordSq_comm, h0] at hle
    linarith

/-- The Riesz potential is continuous on squared chord lengths bounded away from zero. -/
theorem continuousOn_riesz (s η : ℝ) (hs : 0 < s) (hη : 0 < η) :
    ContinuousOn (riesz s) (Set.Ici η) := by
  have h : (riesz s : ℝ → ℝ) = fun u => u ^ (-s / 2) := funext fun u => riesz_of_pos hs
  rw [h]
  exact ContinuousOn.rpow_const (f := id) continuous_id.continuousOn fun u hu =>
    Or.inl (ne_of_gt (lt_of_lt_of_le hη hu))

theorem continuousOn_energy_riesz (s : ℝ) (hs : 0 < s) :
    ContinuousOn (fun X : Config 5 => energy (riesz s) X) (separated (cutoff s)) := by
  unfold energy
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
  by_cases hij : i < j
  · simp only [ite_eq_left hij]
    exact (continuousOn_riesz s (cutoff s) hs (cutoff_pos s hs)).comp
      (continuous_chordSq i j).continuousOn (fun X hX => hX i j hij)
  · simp only [ite_eq_right hij]
    exact continuousOn_const

/-! ### Energy bounds -/

/-- A single pair term is a lower bound for the energy when all terms are nonnegative. -/
theorem energy_term_le {n : ℕ} {F : ℝ → ℝ} (hF : ∀ u, 0 ≤ u → 0 ≤ F u) (X : Config n)
    (i j : Fin n) (hij : i < j) : F (chordSq (X i) (X j)) ≤ energy F X := by
  have hterm : ∀ i j : Fin n, 0 ≤ if i < j then F (chordSq (X i) (X j)) else 0 := by
    intro i j
    split
    · exact hF _ (chordSq_nonneg _ _)
    · exact le_refl 0
  have hrow : ∀ i : Fin n, 0 ≤ ∑ j : Fin n, (if i < j then F (chordSq (X i) (X j)) else 0) :=
    fun i => Finset.sum_nonneg fun j _ => hterm i j
  unfold energy
  calc
    F (chordSq (X i) (X j)) = if i < j then F (chordSq (X i) (X j)) else 0 := by
      rw [ite_eq_left hij]
    _ ≤ ∑ j' : Fin n, (if i < j' then F (chordSq (X i) (X j')) else 0) :=
      Finset.single_le_sum (fun j _ => hterm i j) (Finset.mem_univ j)
    _ ≤ ∑ i' : Fin n, ∑ j' : Fin n, (if i' < j' then F (chordSq (X i') (X j')) else 0) :=
      Finset.single_le_sum (fun i _ => hrow i) (Finset.mem_univ i)

/-- A valid configuration leaving the separated set has a chord term above the reference energy. -/
theorem refEnergy_lt_of_not_mem (s : ℝ) (hs : 0 < s) {Y : Config 5} (hY : Valid Y)
    (hYK : Y ∉ separated (cutoff s)) : refEnergy s < energy (riesz s) Y := by
  unfold separated at hYK
  simp only [Set.mem_ofPred_eq] at hYK
  push Not at hYK
  obtain ⟨i, j, hij, hlt⟩ := hYK
  have hpos : 0 < chordSq (Y i) (Y j) := chordSq_pos (hY.ne (ne_of_lt hij))
  have hneg : (-s / 2 : ℝ) < 0 := by
    rw [neg_div]
    exact neg_lt_zero.mpr (div_pos hs (by norm_num))
  have h1 : refEnergy s < riesz s (chordSq (Y i) (Y j)) := by
    rw [riesz_of_pos hs, ← cutoff_rpow s hs]
    exact Real.rpow_lt_rpow_of_neg hpos hlt hneg
  have h2 : riesz s (chordSq (Y i) (Y j)) ≤ energy (riesz s) Y :=
    energy_term_le (F := riesz s)
      (fun u hu => by rw [riesz_of_pos hs]; exact Real.rpow_nonneg hu _) Y i j hij
  exact lt_of_lt_of_le h1 h2

/-! ### The minimizer -/

theorem proof : FivePointEnergy.TaskStatements.G0.G0_3 := by
  intro s hs
  have hne : (separated (cutoff s)).Nonempty := ⟨tbp, tbp_mem_separated s hs⟩
  obtain ⟨X₀, hX₀K, hX₀⟩ :=
    (isCompact_separated (cutoff s)).exists_isMinOn hne (continuousOn_energy_riesz s hs)
  refine ⟨X₀, valid_of_mem_separated (cutoff_pos s hs) hX₀K, ?_⟩
  intro Y hY
  by_cases hYK : Y ∈ separated (cutoff s)
  · exact hX₀ hYK
  · have h1 : energy (riesz s) X₀ ≤ refEnergy s := hX₀ (tbp_mem_separated s hs)
    exact (h1.trans_lt (refEnergy_lt_of_not_mem s hs hY hYK)).le

end FivePointEnergy.Tasks.G0.Task_G0_3

-- Local axiom audit (the project's `verify_task.py` repeats this on the delivered module).
#print axioms FivePointEnergy.Tasks.G0.Task_G0_3.proof
