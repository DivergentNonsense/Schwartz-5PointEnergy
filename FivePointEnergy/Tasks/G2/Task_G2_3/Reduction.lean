module

public import FivePointEnergy.Tasks.G2.Task_G2_6.Energy
public import FivePointEnergy.Tasks.G2.Task_G2_4
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.FinRange
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The exact decomposition into the selected point-pair derivatives, and order invariance of
mixed coordinate derivatives. Both reductions are independent of the centre coefficient data. -/

@[expose] public section

open scoped BigOperators

namespace FivePointEnergy.Tasks.G2.Task_G2_3

open FivePointEnergy.TaskStatements.G2
open FivePointEnergy.Tasks.G2.Task_G2_6.Energy

/-- The local coordinate that reads the given global coordinate, if there is one. -/
def projectIndex {n : ℕ} (sel : Fin n → Option (Fin 7)) (i : Fin 7) : Option (Fin n) :=
  (List.finRange n).find? (fun j => decide (sel j = some i))

theorem projectIndex_isSome {n : ℕ} (sel : Fin n → Option (Fin 7)) (i : Fin 7) :
    (projectIndex sel i).isSome ↔ ∃ j, sel j = some i := by
  simp [projectIndex]

/-- The local directions for a derivative word. An absent coordinate makes the derivative of
that term vanish. -/
def projectWord {n m : ℕ} (sel : Fin n → Option (Fin 7)) (I : Fin m → Fin 7) :
    Option (Fin m → Fin n) :=
  if h : ∀ t, (projectIndex sel (I t)).isSome then
    some (fun t => (projectIndex sel (I t)).get (h t))
  else none

private theorem projectIndex_get {n : ℕ} {sel : Fin n → Option (Fin 7)} {i : Fin 7}
    (h : (projectIndex sel i).isSome) : sel ((projectIndex sel i).get h) = some i := by
  have heq := (Option.some_get h).symm
  have hp := List.find?_some (by exact heq : (List.finRange n).find?
    (fun j => decide (sel j = some i)) = some ((projectIndex sel i).get h))
  exact of_decide_eq_true hp

/-- Mixed differentiation commutes with projecting onto the coordinates of a term. If a
coordinate does not appear in that term, multilinearity instead gives zero. -/
theorem mixedPartial_comp_selMap {n m : ℕ} {f : Coord n → ℝ} (hf : ContDiff ℝ ⊤ f)
    {sel : Fin n → Option (Fin 7)} (hinj : ∀ r r' i, sel r = some i → sel r' = some i → r = r')
    (I : Fin m → Fin 7) (q : Coordinates) :
    mixedPartial I (f ∘ selMap sel) q =
      match projectWord sel I with
      | none => 0
      | some J => mixedPartial J f (selMap sel q) := by
  unfold projectWord
  split_ifs with hall
  · unfold mixedPartial
    rw [ContinuousLinearMap.iteratedFDeriv_comp_right (selMap sel) hf q le_top,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1
    funext t
    exact selMap_coordDirection_some (projectIndex_get (hall t))
      (fun j h => hinj j _ _ h (projectIndex_get (hall t)))
  · simp only [not_forall, projectIndex_isSome, not_exists] at hall
    obtain ⟨t, ht⟩ := hall
    unfold mixedPartial
    rw [ContinuousLinearMap.iteratedFDeriv_comp_right (selMap sel) hf q le_top,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    exact ContinuousMultilinearMap.map_coord_zero _ t (selMap_coordDirection_none ht)

private theorem mixedPartial_sum_general {ι : Type*} {m : ℕ} (u : Finset ι)
    {g : ι → Coordinates → ℝ} (hg : ∀ s ∈ u, ContDiff ℝ ⊤ (g s))
    (I : Fin m → Fin 7) (q : Coordinates) :
    mixedPartial I (fun x => ∑ s ∈ u, g s x) q = ∑ s ∈ u, mixedPartial I (g s) q := by
  unfold mixedPartial
  rw [iteratedFDeriv_fun_sum_apply fun s hs => ((hg s hs).contDiffAt).of_le le_top]
  simp

private theorem mixedPartial_const_mul_general {m : ℕ} (c : ℝ) {g : Coordinates → ℝ}
    (hg : ContDiff ℝ ⊤ g) (I : Fin m → Fin 7) (q : Coordinates) :
    mixedPartial I (fun x => c * g x) q = c * mixedPartial I g q := by
  unfold mixedPartial
  have h := iteratedFDeriv_const_smul_apply' (a := c) (i := m) (hg.contDiffAt.of_le le_top)
    (x := q)
  simp only [smul_eq_mul] at h
  rw [h]
  rfl

private theorem mixedPartial_add_general {m : ℕ} {g h : Coordinates → ℝ}
    (hg : ContDiff ℝ ⊤ g) (hh : ContDiff ℝ ⊤ h) (I : Fin m → Fin 7) (q : Coordinates) :
    mixedPartial I (fun x => g x + h x) q = mixedPartial I g q + mixedPartial I h q := by
  unfold mixedPartial
  have hfun : (fun x => g x + h x) = g + h := rfl
  rw [hfun, iteratedFDeriv_add_apply (hg.contDiffAt.of_le le_top) (hh.contDiffAt.of_le le_top)]
  rfl

/-- Exact centre derivative as a sum over the terms whose point-pair support contains the word. -/
theorem mixedPartial_localEnergy {m : ℕ} (a : LocalPotential) (I : Fin m → Fin 7) :
    mixedPartial I (localEnergy a) tbpCenter =
      ∑ k ∈ usedExponents, coeff a k *
        ((∑ i : Fin 4, match projectWord (northSel i) I with
            | none => 0
            | some J => mixedPartial J (northPower k) (selMap (northSel i) tbpCenter)) +
          ∑ i : Fin 4, ∑ j : Fin 4, if i < j then
            (match projectWord (pairSel i j) I with
              | none => 0
              | some J => mixedPartial J (pairPower k) (selMap (pairSel i j) tbpCenter)) else 0) := by
  rw [localEnergy_eq, mixedPartial_sum_general _
    (fun k _ => (contDiff_const).mul (contDiff_termSum k))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mixedPartial_const_mul_general _ (contDiff_termSum k)]
  congr 1
  unfold termSum
  rw [mixedPartial_add_general (ContDiff.sum fun i _ => contDiff_north_term k i)
    (ContDiff.sum fun i _ => ContDiff.sum fun j _ => contDiff_pair_term k i j),
    mixedPartial_sum_general _ (fun i _ => contDiff_north_term k i),
    mixedPartial_sum_general _ (fun i _ => ContDiff.sum fun j _ => contDiff_pair_term k i j)]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    cases h : projectWord (northSel i) I <;>
      simpa only [h] using
        (mixedPartial_comp_selMap (contDiff_northPower k) (northSel_inj i) I tbpCenter)
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [mixedPartial_sum_general _ (fun j _ => contDiff_pair_term k i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, ite_true]
      cases h : projectWord (pairSel i j) I <;>
        simpa only [h] using
          (mixedPartial_comp_selMap (contDiff_pairPower k) (pairSel_inj i j hij) I tbpCenter)
    · simp [hij, mixedPartial]

/-- Enumerate the nondecreasing tuples of length `m` with entries in `[lo,n)`. -/
def wordsGE (n : ℕ) : (m : ℕ) → ℕ → List (Fin m → Fin n)
  | 0, _ => [Fin.elim0]
  | m + 1, lo => (List.finRange n).filter (fun i => decide (lo ≤ i.val)) |>.flatMap
      (fun i => (wordsGE n m i.val).map (Fin.cons i))

theorem mem_wordsGE {n m lo : ℕ} {I : Fin m → Fin n} (mono : Monotone I)
    (lower : ∀ i, lo ≤ (I i).val) : I ∈ wordsGE n m lo := by
  induction m generalizing lo with
  | zero => simp [wordsGE, Subsingleton.elim I (Fin.elim0 : Fin 0 → Fin n)]
  | succ m ih =>
    rw [wordsGE, List.mem_flatMap]
    refine ⟨I 0, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true (lower _)⟩, ?_⟩
    refine List.mem_map.mpr ⟨I ∘ Fin.succ, ?_, Fin.cons_self_tail I⟩
    exact ih (mono.comp Fin.strictMono_succ.monotone) (fun j => mono (Fin.zero_le j.succ))

noncomputable section

/-- Apply directional derivatives in the order in which the indices occur in the list. -/
private def wordDeriv {n : ℕ} (word : List (Fin n)) (F : Coord n → ℝ) : Coord n → ℝ :=
  word.foldl (fun f i q => fderiv ℝ f q (coordDirection i)) F

private theorem contDiff_directional {n : ℕ} {F : Coord n → ℝ} (hF : ContDiff ℝ ⊤ F)
    (u : Coord n) : ContDiff ℝ ⊤ (fun q => fderiv ℝ F q u) :=
  (hF.fderiv_right le_top).clm_apply contDiff_const

private theorem fderiv_directional_apply {n : ℕ} {F : Coord n → ℝ} (hF : ContDiff ℝ ⊤ F)
    (u v q : Coord n) :
    fderiv ℝ (fun x => fderiv ℝ F x u) q v = fderiv ℝ (fderiv ℝ F) q v u := by
  have H : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) q) q :=
    ((hF.fderiv_right (m := ⊤) le_top).differentiable (by simp) q).hasFDerivAt
  have heq := congrArg (fun L : Coord n →L[ℝ] ℝ => L v)
    (H.clm_apply (hasFDerivAt_const u q)).fderiv
  simpa only [add_apply, ContinuousLinearMap.comp_apply,
    zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply] using heq

private theorem fderiv_directional_comm {n : ℕ} {F : Coord n → ℝ} (hF : ContDiff ℝ ⊤ F)
    (u v q : Coord n) :
    fderiv ℝ (fun x => fderiv ℝ F x u) q v = fderiv ℝ (fun x => fderiv ℝ F x v) q u := by
  rw [fderiv_directional_apply hF, fderiv_directional_apply hF]
  exact (hF.contDiffAt (x := q)).isSymmSndFDerivAt (n := ⊤) (by simp) |>.eq v u

private theorem wordDeriv_perm {n : ℕ} {words other : List (Fin n)} (hp : words.Perm other)
    {F : Coord n → ℝ} (hF : ContDiff ℝ ⊤ F) : wordDeriv words F = wordDeriv other F := by
  induction hp generalizing F with
  | nil => rfl
  | cons i hp ih => exact ih (contDiff_directional hF (coordDirection i))
  | swap i j tail =>
    simp only [wordDeriv, List.foldl_cons]
    congr 1
    funext q
    exact fderiv_directional_comm hF _ _ q
  | trans h1 h2 ih1 ih2 => exact (ih1 hF).trans (ih2 hF)

private theorem mixedPartial_eq_wordDeriv {n m : ℕ} (I : Fin m → Fin n) {F : Coord n → ℝ}
    (hF : ContDiff ℝ ⊤ F) (q : Coord n) : mixedPartial I F q = wordDeriv (List.ofFn I) F q := by
  induction m generalizing F with
  | zero => simp [mixedPartial, wordDeriv]
  | succ m ih =>
    unfold mixedPartial
    rw [show (fun t : Fin (m + 1) => coordDirection (I t)) =
      Fin.cons (coordDirection (I 0)) (fun t : Fin m => coordDirection (I t.succ)) from by
        funext t; cases t using Fin.cases <;> simp]
    rw [Task_G2_4.iteratedFDeriv_succ_apply_cons m F hF q]
    rw [show (fun t : Fin m => coordDirection (I t.succ)) =
      (fun t => coordDirection ((I ∘ Fin.succ) t)) from rfl]
    rw [← mixedPartial, ih (I ∘ Fin.succ) (contDiff_directional hF _), List.ofFn_succ]
    rfl

/-- Mixed coordinate derivatives of a smooth energy are invariant under permutation of the word. -/
theorem mixedPartial_perm {n m : ℕ} {F : Coord n → ℝ} (hF : ContDiff ℝ ⊤ F)
    {I J : Fin m → Fin n} (hIJ : (List.ofFn I).Perm (List.ofFn J)) (q : Coord n) :
    mixedPartial I F q = mixedPartial J F q := by
  rw [mixedPartial_eq_wordDeriv I hF, mixedPartial_eq_wordDeriv J hF, wordDeriv_perm hIJ hF]

/-- Every mixed coordinate derivative is attained by a nondecreasing coordinate word. -/
theorem mixedPartial_sorted {n m : ℕ} {F : Coord n → ℝ} (hF : ContDiff ℝ ⊤ F)
    (I : Fin m → Fin n) (q : Coord n) :
    ∃ J : Fin m → Fin n, Monotone J ∧ mixedPartial I F q = mixedPartial J F q :=
  ⟨I ∘ Tuple.sort I, Tuple.monotone_sort I,
    mixedPartial_perm hF ((Tuple.sort I).ofFn_comp_perm I).symm q⟩

end

end FivePointEnergy.Tasks.G2.Task_G2_3
