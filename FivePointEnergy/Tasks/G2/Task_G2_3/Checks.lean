module

public import FivePointEnergy.Tasks.G2.Task_G2_3.Aggregate
public import FivePointEnergy.Tasks.G2.Task_G2_3.Bounds
import Mathlib.Tactic.NormNum

/-! Kernel replay of rational strict inequalities for every sorted coordinate word. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G2.Task_G2_3

open FivePointEnergy.TaskStatements.G2

/-- Exact derivative evaluation may be replaced by an equivalent evaluator for replay. -/
abbrev CenterEvaluator := ∀ (_a : LocalPotential) {m : ℕ}, (Fin m → Fin 7) → Quad

/-- Compare the scaled rational enclosure for one coordinate word. -/
def checkWord (compute : CenterEvaluator) (a : LocalPotential) {m : ℕ}
    (scale limit : ℚ) (I : Fin m → Fin 7) : Bool :=
  decide (scale * absoluteBound (compute a I) < limit)

/-- Check all sorted coordinate words of length `m` with labels at least `lo`. -/
def verifyOrder (compute : CenterEvaluator) (a : LocalPotential) (m lo : ℕ)
    (scale limit : ℚ) : Bool :=
  (wordsGE 7 m lo).all (checkWord compute a scale limit)

/-- Check words of length `m + 1` with one fixed first label. -/
def verifyHead (compute : CenterEvaluator) (a : LocalPotential) (m : ℕ) (head : Fin 7)
    (scale limit : ℚ) : Bool :=
  ((wordsGE 7 m head.val).map (fun I => (Fin.cons head I : Fin (m + 1) → Fin 7))).all
    (checkWord compute a scale limit)

/-- Check all sorted words with the specified first two entries. -/
def verifyPrefix (compute : CenterEvaluator) (a : LocalPotential) (m : ℕ) (head next : Fin 7)
    (scale limit : ℚ) : Bool :=
  ((wordsGE 7 m next.val).map (fun I => Fin.cons head (Fin.cons next I))).all
    (checkWord compute a scale limit)

theorem verifyOrder_succ_of_heads {compute : CenterEvaluator} {a : LocalPotential} {m lo : ℕ}
    {scale limit : ℚ}
    (heads : ∀ head : Fin 7, lo ≤ head.val → verifyHead compute a m head scale limit = true) :
    verifyOrder compute a (m + 1) lo scale limit = true := by
  rw [verifyOrder, wordsGE, List.all_eq_true]
  intro I hI
  obtain ⟨head, hhead, hI⟩ := List.mem_flatMap.mp hI
  have hlo : lo ≤ head.val := of_decide_eq_true (List.mem_filter.mp hhead).2
  have h := heads head hlo
  rw [verifyHead, List.all_eq_true] at h
  exact h I hI

theorem verifyHead_succ_of_prefixes {compute : CenterEvaluator} {a : LocalPotential} {m : ℕ}
    {head : Fin 7} {scale limit : ℚ}
    (prefixes : ∀ next : Fin 7, head.val ≤ next.val →
      verifyPrefix compute a m head next scale limit = true) :
    verifyHead compute a (m + 1) head scale limit = true := by
  rw [verifyHead, List.all_eq_true]
  intro I hI
  obtain ⟨tail, htail, rfl⟩ := List.mem_map.mp hI
  rw [wordsGE, List.mem_flatMap] at htail
  obtain ⟨next, hnext, htail⟩ := htail
  have hlo : head.val ≤ next.val := of_decide_eq_true (List.mem_filter.mp hnext).2
  obtain ⟨rest, hrest, rfl⟩ := List.mem_map.mp htail
  exact List.all_eq_true.mp (prefixes next hlo) _ (List.mem_map.mpr ⟨rest, hrest, rfl⟩)

private theorem scaled_abs_bound_of_verify {compute : CenterEvaluator}
    (same : ∀ (a : LocalPotential) {m : ℕ} (I : Fin m → Fin 7), compute a I = centerEnergyQ a I)
    {a : LocalPotential} {m lo : ℕ} {scale limit : ℚ}
    (hscale : 0 ≤ scale) (hverify : verifyOrder compute a m lo scale limit = true)
    {I : Fin m → Fin 7} (hI : I ∈ wordsGE 7 m lo) :
    (scale : ℝ) * |realValue (centerEnergyQ a I)| < (limit : ℝ) := by
  have hb := List.all_eq_true.mp hverify I hI
  have hr : scale * absoluteBound (compute a I) < limit := of_decide_eq_true hb
  have hr' : (scale : ℝ) * (absoluteBound (compute a I) : ℝ) < (limit : ℝ) := by
    exact_mod_cast hr
  rw [← same a I]
  exact (mul_le_mul_of_nonneg_left (abs_realValue_le (compute a I)) (by exact_mod_cast hscale)).trans_lt hr'

/-- Exact rational counterpart of the factor `taylorScale ^ n / n!`. -/
def checkScale (n : ℕ) : ℚ := (7 / 131072) ^ n / n.factorial

private theorem checkScale_nonneg (n : ℕ) : 0 ≤ checkScale n := by
  unfold checkScale
  positivity

private theorem cast_checkScale (n : ℕ) : (checkScale n : ℝ) = taylorScale ^ n / n.factorial := by
  rw [checkScale, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, taylorScale]
  congr 2
  norm_num

/-- Turn completed kernel replays into the registered G2-3 theorem. -/
theorem proof_of_verify {compute : CenterEvaluator}
    (same : ∀ (a : LocalPotential) {m : ℕ} (I : Fin m → Fin 7), compute a I = centerEnergyQ a I)
    (third : ∀ a, verifyOrder compute a 3 0 1 45893 = true)
    (higher : ∀ a (j : Fin 3), verifyOrder compute a (j.val + 4) 0 (checkScale (j.val + 1)) 75 = true) :
    G2_3 := by
  apply proof_of_checks
  · intro a I hI
    simpa using scaled_abs_bound_of_verify same (by norm_num) (third a) hI
  · intro a j I hI
    have h := scaled_abs_bound_of_verify same (checkScale_nonneg _) (higher a j) hI
    simpa only [cast_checkScale, div_mul_eq_mul_div, Rat.cast_ofNat] using h

end FivePointEnergy.Tasks.G2.Task_G2_3
