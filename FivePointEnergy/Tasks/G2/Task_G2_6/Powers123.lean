module

public import FivePointEnergy.TaskStatements.Numerics.G2
public import FivePointEnergy.Tasks.G2.Task_G2_4
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # G2-6, base powers 1, 2 and 3 (Schwartz v4, §5.5, Lemma 5.6)

The scope `G2-6 · k=1,2,3` of the seventh-derivative certificates. For each `k` the single
number `bound k = 36^k ∏_{j<7} 4(k + j)` controls every seventh mixed partial of `pairPower k`
and of `northPower k`, over all of space and for every derivative word.

* `pairBase` is the list `pairTerms` of seven `DerivativeTerm`s with absolute coefficient sum
  `36` and denominator powers `1`. Its `k`-th power is a product list with absolute
  coefficient sum `36^k` and denominator powers `k`.
* One quotient-rule step of G2-4 multiplies the absolute coefficient sum by at most `4P`,
  where `P` bounds the denominator powers and `degreeOK` bounds the differentiated exponent,
  and it raises `P` by one. Seven steps give the factor `∏_{j<7} 4(k + j)`.
* `termBound` bounds each term by its absolute coefficient, and `iteratedCorrect` identifies a
  mixed partial with the derived list.
* `northBase` is the same construction composed with the embedding `(a, b) ↦ (a, b, 0, 0)`,
  with absolute coefficient sum `8^k ≤ 36^k`.

The three scaled bounds `taylorScale^4 · 4 · bound k / 24 ≤ 1/2` are exact rational checks.
-/

namespace FivePointEnergy.Tasks.G2.Task_G2_6.Powers123

public abbrev Statement : Prop :=
  FivePointEnergy.TaskStatements.Numerics.G2.Powers123

@[expose] public section

open FivePointEnergy.TaskStatements.G2
open FivePointEnergy.TaskStatements.Numerics.G2

/-! ### Products of term lists -/

/-- The product of two monomial terms over the same pair of denominators. -/
def termMul (T U : DerivativeTerm) : DerivativeTerm :=
  ⟨T.coeff * U.coeff, T.exp + U.exp, T.leftPower + U.leftPower, T.rightPower + U.rightPower⟩

def mulTerms (s t : List DerivativeTerm) : List DerivativeTerm :=
  s.flatMap fun T => t.map (termMul T)

def oneTerm : DerivativeTerm := ⟨1, 0, 0, 0⟩

def powTerms (s : List DerivativeTerm) : ℕ → List DerivativeTerm
  | 0 => [oneTerm]
  | k + 1 => mulTerms (powTerms s k) s

@[simp] theorem evalTerms_nil (q : Coord 4) : evalTerms [] q = 0 := rfl

@[simp] theorem evalTerms_cons (T : DerivativeTerm) (ts : List DerivativeTerm) (q : Coord 4) :
    evalTerms (T :: ts) q = T.eval q + evalTerms ts q := by
  simp [evalTerms]

@[simp] theorem evalTerms_append (s t : List DerivativeTerm) (q : Coord 4) :
    evalTerms (s ++ t) q = evalTerms s q + evalTerms t q := by
  simp [evalTerms]

theorem eval_termMul (T U : DerivativeTerm) (q : Coord 4) :
    (termMul T U).eval q = T.eval q * U.eval q := by
  simp only [DerivativeTerm.eval, termMul, Pi.add_apply, pow_add, Finset.prod_mul_distrib,
    Int.cast_mul]
  rw [div_mul_div_comm]
  congr 1 <;> ring

theorem evalTerms_map_termMul (T : DerivativeTerm) (t : List DerivativeTerm) (q : Coord 4) :
    evalTerms (t.map (termMul T)) q = T.eval q * evalTerms t q := by
  induction t with
  | nil => simp
  | cons U t ih => simp [ih, eval_termMul, mul_add]

theorem evalTerms_mulTerms (s t : List DerivativeTerm) (q : Coord 4) :
    evalTerms (mulTerms s t) q = evalTerms s q * evalTerms t q := by
  induction s with
  | nil => simp [mulTerms]
  | cons T s ih =>
    simp only [mulTerms, List.flatMap_cons, evalTerms_append, evalTerms_cons] at ih ⊢
    rw [evalTerms_map_termMul, ih, add_mul]

theorem evalTerms_powTerms (s : List DerivativeTerm) (k : ℕ) (q : Coord 4) :
    evalTerms (powTerms s k) q = evalTerms s q ^ k := by
  induction k with
  | zero => simp [powTerms, oneTerm, DerivativeTerm.eval]
  | succ k ih => rw [powTerms, evalTerms_mulTerms, ih, pow_succ]

/-! ### Absolute coefficient sums -/

/-- The absolute coefficient sum of a term list. -/
def weight (terms : List DerivativeTerm) : ℕ := (terms.map fun T => T.coeff.natAbs).sum

@[simp] theorem weight_nil : weight [] = 0 := rfl

@[simp] theorem weight_cons (T : DerivativeTerm) (ts : List DerivativeTerm) :
    weight (T :: ts) = T.coeff.natAbs + weight ts := by
  simp [weight]

@[simp] theorem weight_append (s t : List DerivativeTerm) :
    weight (s ++ t) = weight s + weight t := by
  simp [weight]

theorem weight_map_termMul (T : DerivativeTerm) (t : List DerivativeTerm) :
    weight (t.map (termMul T)) = T.coeff.natAbs * weight t := by
  induction t with
  | nil => simp
  | cons U t ih => simp [ih, termMul, Int.natAbs_mul, mul_add]

theorem weight_mulTerms (s t : List DerivativeTerm) :
    weight (mulTerms s t) = weight s * weight t := by
  induction s with
  | nil => simp [mulTerms]
  | cons T s ih =>
    simp only [mulTerms, List.flatMap_cons, weight_append, weight_cons] at ih ⊢
    rw [weight_map_termMul, ih, add_mul]

theorem weight_powTerms (s : List DerivativeTerm) (k : ℕ) :
    weight (powTerms s k) = weight s ^ k := by
  induction k with
  | zero => simp [powTerms, oneTerm]
  | succ k ih => rw [powTerms, weight_mulTerms, ih, pow_succ]

/-! ### The degree invariant -/

/-- A term is degree-controlled or zero, with both denominator powers at most `P`. -/
def GoodTerm (P : ℕ) (T : DerivativeTerm) : Prop :=
  (T.coeff = 0 ∨ T.degreeOK) ∧ T.leftPower ≤ P ∧ T.rightPower ≤ P

def Good (P : ℕ) (terms : List DerivativeTerm) : Prop := ∀ T ∈ terms, GoodTerm P T

theorem goodTerm_termMul {P Q : ℕ} {T U : DerivativeTerm} (hT : GoodTerm P T)
    (hU : GoodTerm Q U) : GoodTerm (P + Q) (termMul T U) := by
  obtain ⟨hT0, hTL, hTR⟩ := hT
  obtain ⟨hU0, hUL, hUR⟩ := hU
  refine ⟨?_, by simp only [termMul]; omega, by simp only [termMul]; omega⟩
  rcases hT0 with h | h
  · exact .inl (by simp [termMul, h])
  rcases hU0 with h' | h'
  · exact .inl (by simp [termMul, h'])
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  exact .inr ⟨by simp only [termMul, Pi.add_apply]; omega,
    by simp only [termMul, Pi.add_apply]; omega⟩

theorem good_mulTerms {P Q : ℕ} {s t : List DerivativeTerm} (hs : Good P s) (ht : Good Q t) :
    Good (P + Q) (mulTerms s t) := by
  intro T hT
  simp only [mulTerms, List.mem_flatMap, List.mem_map] at hT
  obtain ⟨A, hA, B, hB, rfl⟩ := hT
  exact goodTerm_termMul (hs A hA) (ht B hB)

theorem good_powTerms {s : List DerivativeTerm} (hs : Good 1 s) (k : ℕ) :
    Good k (powTerms s k) := by
  induction k with
  | zero =>
    intro T hT
    simp only [powTerms, List.mem_singleton] at hT
    subst hT
    exact ⟨.inr ⟨by simp [oneTerm], by simp [oneTerm]⟩, by simp [oneTerm], by simp [oneTerm]⟩
  | succ k ih => exact good_mulTerms ih hs

/-! ### One quotient-rule step and a derivative word -/

/-- One step multiplies the absolute coefficient sum by at most `4P` and raises `P` by one. -/
theorem step_bound {P : ℕ} {T : DerivativeTerm} (hT : GoodTerm P T) (i : Fin 4) :
    Good (P + 1) (T.step i) ∧ weight (T.step i) ≤ 4 * P * T.coeff.natAbs := by
  obtain ⟨hT0, hTL, hTR⟩ := hT
  constructor
  · intro U hU
    have hdeg : U.coeff = 0 ∨ U.degreeOK := by
      rcases hT0 with h | h
      · left
        simp only [DerivativeTerm.step, List.mem_cons, List.not_mem_nil, or_false] at hU
        rcases hU with rfl | rfl <;> simp [h]
      · exact Task_G2_4.proof.stepDegree T i h U hU
    simp only [DerivativeTerm.step, List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with rfl | rfl
    · exact ⟨hdeg, by dsimp only; omega, by dsimp only; omega⟩
    · refine ⟨hdeg, ?_, ?_⟩ <;> dsimp only <;> split_ifs <;> omega
  · rcases hT0 with h | h
    · simp [DerivativeTerm.step, h]
    · obtain ⟨h1, h2⟩ := h
      by_cases hi : i.val < 2
      · have he : T.exp i ≤ 2 * T.leftPower := by
          have : T.exp i ≤ T.exp 0 + T.exp 1 := by
            fin_cases i <;> simp at hi ⊢
          omega
        have hw : weight (T.step i) =
            T.coeff.natAbs * T.exp i + 2 * T.leftPower * T.coeff.natAbs := by
          simp [DerivativeTerm.step, hi, Int.natAbs_mul]
        rw [hw]
        calc T.coeff.natAbs * T.exp i + 2 * T.leftPower * T.coeff.natAbs
            ≤ T.coeff.natAbs * (2 * T.leftPower) + 2 * T.leftPower * T.coeff.natAbs := by
              gcongr
          _ = 4 * T.leftPower * T.coeff.natAbs := by ring
          _ ≤ 4 * P * T.coeff.natAbs := by gcongr
      · have he : T.exp i ≤ 2 * T.rightPower := by
          have : T.exp i ≤ T.exp 2 + T.exp 3 := by
            fin_cases i <;> simp at hi ⊢
          omega
        have hw : weight (T.step i) =
            T.coeff.natAbs * T.exp i + 2 * T.rightPower * T.coeff.natAbs := by
          simp [DerivativeTerm.step, hi, Int.natAbs_mul]
        rw [hw]
        calc T.coeff.natAbs * T.exp i + 2 * T.rightPower * T.coeff.natAbs
            ≤ T.coeff.natAbs * (2 * T.rightPower) + 2 * T.rightPower * T.coeff.natAbs := by
              gcongr
          _ = 4 * T.rightPower * T.coeff.natAbs := by ring
          _ ≤ 4 * P * T.coeff.natAbs := by gcongr

theorem flatMap_step_bound {P : ℕ} {terms : List DerivativeTerm} (h : Good P terms)
    (i : Fin 4) :
    Good (P + 1) (terms.flatMap fun T => T.step i) ∧
      weight (terms.flatMap fun T => T.step i) ≤ 4 * P * weight terms := by
  induction terms with
  | nil => exact ⟨fun _ hT => by simp at hT, by simp⟩
  | cons T terms ih =>
    have hT : GoodTerm P T := h T (by simp)
    have hrest : Good P terms := fun U hU => h U (by simp [hU])
    obtain ⟨hg, hw⟩ := step_bound hT i
    obtain ⟨hg', hw'⟩ := ih hrest
    refine ⟨?_, ?_⟩
    · intro U hU
      rw [List.flatMap_cons, List.mem_append] at hU
      rcases hU with hU | hU
      · exact hg U hU
      · exact hg' U hU
    · rw [List.flatMap_cons, weight_append, weight_cons]
      calc weight (T.step i) + weight (terms.flatMap fun T => T.step i)
          ≤ 4 * P * T.coeff.natAbs + 4 * P * weight terms := Nat.add_le_add hw hw'
        _ = 4 * P * (T.coeff.natAbs + weight terms) := by ring

/-- A derivative word of length `m` multiplies the weight by at most `∏_{j<m} 4(P + j)`. -/
theorem deriveTerms_bound (word : List (Fin 4)) : ∀ {P : ℕ} {terms : List DerivativeTerm},
    Good P terms → Good (P + word.length) (deriveTerms word terms) ∧
      weight (deriveTerms word terms) ≤
        weight terms * ∏ j ∈ Finset.range word.length, 4 * (P + j) := by
  induction word with
  | nil => exact fun h => ⟨h, by simp [deriveTerms]⟩
  | cons i word ih =>
    intro P terms h
    obtain ⟨hg, hw⟩ := flatMap_step_bound h i
    obtain ⟨hg', hw'⟩ := ih hg
    have hstep : deriveTerms (i :: word) terms =
        deriveTerms word (terms.flatMap fun T => T.step i) := rfl
    have hprod : ∏ j ∈ Finset.range word.length, 4 * (P + 1 + j) =
        ∏ j ∈ Finset.range word.length, 4 * (P + (j + 1)) :=
      Finset.prod_congr rfl fun j _ => by ring
    rw [hstep, List.length_cons]
    refine ⟨by rw [show P + (word.length + 1) = P + 1 + word.length by ring]; exact hg', ?_⟩
    rw [Finset.prod_range_succ', ← hprod]
    calc weight (deriveTerms word (terms.flatMap fun T => T.step i))
        ≤ weight (terms.flatMap fun T => T.step i) *
            ∏ j ∈ Finset.range word.length, 4 * (P + 1 + j) := hw'
      _ ≤ 4 * P * weight terms * ∏ j ∈ Finset.range word.length, 4 * (P + 1 + j) :=
          Nat.mul_le_mul_right _ hw
      _ = weight terms * ((∏ j ∈ Finset.range word.length, 4 * (P + 1 + j)) * (4 * (P + 0))) := by
          ring

/-! ### From weights to mixed partials -/

theorem abs_eval_le_natAbs {T : DerivativeTerm} (hT : T.coeff = 0 ∨ T.degreeOK) (q : Coord 4) :
    |T.eval q| ≤ T.coeff.natAbs := by
  rcases hT with h | h
  · simp [DerivativeTerm.eval, h]
  · calc |T.eval q| ≤ T.bound := Task_G2_4.proof.termBound T q h
      _ ≤ T.coeff.natAbs := by
        unfold DerivativeTerm.bound
        rw [Nat.cast_natAbs, Int.cast_abs]
        exact div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))

theorem abs_evalTerms_le {P : ℕ} {terms : List DerivativeTerm} (h : Good P terms)
    (q : Coord 4) : |evalTerms terms q| ≤ weight terms := by
  induction terms with
  | nil => simp
  | cons T terms ih =>
    rw [evalTerms_cons, weight_cons, Nat.cast_add]
    have hT := (h T (by simp)).1
    have hrest : Good P terms := fun U hU => h U (by simp [hU])
    calc |T.eval q + evalTerms terms q| ≤ |T.eval q| + |evalTerms terms q| := abs_add_le _ _
      _ ≤ T.coeff.natAbs + weight terms := add_le_add (abs_eval_le_natAbs hT q) (ih hrest)

/-- Every mixed partial of a list with the invariant is bounded uniformly in the word. -/
theorem abs_mixedPartial_le {P : ℕ} {terms : List DerivativeTerm} (h : Good P terms) {m : ℕ}
    (I : Fin m → Fin 4) (q : Coord 4) :
    |mixedPartial I (evalTerms terms) q| ≤
      ((weight terms * ∏ j ∈ Finset.range m, 4 * (P + j) : ℕ) : ℝ) := by
  rw [Task_G2_4.proof.iteratedCorrect m I terms q]
  obtain ⟨hg, hw⟩ := deriveTerms_bound (List.ofFn I) h
  rw [List.length_ofFn] at hw
  exact (abs_evalTerms_le hg q).trans (by exact_mod_cast hw)

/-! ### The two point-pair potentials -/

/-- `pairBase = 4 (1 + 2ac + 2bd + (a² + b²)(c² + d²)) / (D₁ D₂)` as seven terms. -/
def pairTerms : List DerivativeTerm :=
  [⟨4, ![0, 0, 0, 0], 1, 1⟩, ⟨8, ![1, 0, 1, 0], 1, 1⟩, ⟨8, ![0, 1, 0, 1], 1, 1⟩,
    ⟨4, ![2, 0, 2, 0], 1, 1⟩, ⟨4, ![2, 0, 0, 2], 1, 1⟩, ⟨4, ![0, 2, 2, 0], 1, 1⟩,
    ⟨4, ![0, 2, 0, 2], 1, 1⟩]

/-- `northBase = 4 (a² + b²) / D₁` as two terms in the first pair of coordinates. -/
def northTerms : List DerivativeTerm :=
  [⟨4, ![2, 0, 0, 0], 1, 0⟩, ⟨4, ![0, 2, 0, 0], 1, 0⟩]

theorem weight_pairTerms : weight pairTerms = 36 := by decide

theorem weight_northTerms : weight northTerms = 8 := by decide

theorem good_pairTerms : Good 1 pairTerms := by
  intro T hT
  simp only [pairTerms, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨.inr ⟨by decide, by decide⟩, le_rfl, le_rfl⟩

theorem good_northTerms : Good 1 northTerms := by
  intro T hT
  simp only [northTerms, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl <;> exact ⟨.inr ⟨by decide, by decide⟩, le_rfl, by norm_num⟩

theorem evalTerms_pairTerms (q : Coord 4) :
    evalTerms pairTerms q = pairBase (q 0) (q 1) (q 2) (q 3) := by
  have hD : (1 + q 0 ^ 2 + q 1 ^ 2 : ℝ) ≠ 0 := by positivity
  have hE : (1 + q 2 ^ 2 + q 3 ^ 2 : ℝ) ≠ 0 := by positivity
  simp [pairTerms, DerivativeTerm.eval, Fin.prod_univ_four, pairBase]
  field_simp
  ring

/-- The linear embedding `(a, b) ↦ (a, b, 0, 0)` of the north-pole coordinates. -/
def embedLinear : Coord 2 →ₗ[ℝ] Coord 4 where
  toFun q := WithLp.toLp 2 ![q 0, q 1, 0, 0]
  map_add' x y := by
    ext i
    fin_cases i <;> simp
  map_smul' c x := by
    ext i
    fin_cases i <;> simp

noncomputable def embed : Coord 2 →L[ℝ] Coord 4 := LinearMap.toContinuousLinearMap embedLinear

theorem embed_apply (q : Coord 2) : embed q = WithLp.toLp 2 ![q 0, q 1, 0, 0] := rfl

theorem embed_coordDirection (i : Fin 2) :
    embed (coordDirection i) = coordDirection (Fin.castLE (by norm_num) i) := by
  rw [embed_apply]
  ext j
  fin_cases i <;> fin_cases j <;> simp [coordDirection]

theorem evalTerms_northTerms_embed (q : Coord 2) :
    evalTerms northTerms (embed q) = northBase (q 0) (q 1) := by
  have hD : (1 + q 0 ^ 2 + q 1 ^ 2 : ℝ) ≠ 0 := by positivity
  simp [northTerms, DerivativeTerm.eval, Fin.prod_univ_four, embed_apply, northBase]
  field_simp

theorem mixedPartial_northPower (k : ℕ) (I : Fin 7 → Fin 2) (q : Coord 2) :
    mixedPartial I (northPower k) q =
      mixedPartial (fun j => Fin.castLE (by norm_num) (I j))
        (evalTerms (powTerms northTerms k)) (embed q) := by
  have hfun : northPower k = evalTerms (powTerms northTerms k) ∘ embed := by
    funext p
    simp only [Function.comp_apply, evalTerms_powTerms, evalTerms_northTerms_embed, northPower]
  unfold mixedPartial
  rw [hfun, ContinuousLinearMap.iteratedFDeriv_comp_right embed
    (Task_G2_4.contDiff_evalTerms _) q le_top]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, embed_coordDirection]

/-! ### The three base powers -/

/-- The uniform seventh-derivative bound for base power `k`. -/
def bound (k : ℕ) : ℕ := 36 ^ k * ∏ j ∈ Finset.range 7, 4 * (k + j)

theorem pair_le (k : ℕ) (I : Fin 7 → Fin 4) (q : Coord 4) :
    |mixedPartial I (pairPower k) q| ≤ bound k := by
  have hfun : pairPower k = evalTerms (powTerms pairTerms k) := by
    funext p
    rw [evalTerms_powTerms, evalTerms_pairTerms]
    rfl
  rw [hfun]
  have h := abs_mixedPartial_le (good_powTerms good_pairTerms k) I q
  rwa [weight_powTerms, weight_pairTerms] at h

theorem north_le (k : ℕ) (I : Fin 7 → Fin 2) (q : Coord 2) :
    |mixedPartial I (northPower k) q| ≤ bound k := by
  rw [mixedPartial_northPower]
  have h := abs_mixedPartial_le (good_powTerms good_northTerms k)
    (fun j => Fin.castLE (by norm_num) (I j)) (embed q)
  rw [weight_powTerms, weight_northTerms] at h
  refine h.trans ?_
  exact_mod_cast Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) k)

theorem powerBound_of (k : ℕ) (hk : k ≠ 10)
    (hscale : taylorScale ^ 4 * (4 * (bound k : ℝ)) / 24 ≤ 1 / 2) : PowerBound k :=
  ⟨bound k, Nat.cast_nonneg _, pair_le k, north_le k, by rw [ite_eq_right hk]; exact hscale⟩

theorem scale_one : taylorScale ^ 4 * (4 * (bound 1 : ℝ)) / 24 ≤ 1 / 2 := by
  norm_num [taylorScale, bound, Finset.prod_range_succ]

theorem scale_two : taylorScale ^ 4 * (4 * (bound 2 : ℝ)) / 24 ≤ 1 / 2 := by
  norm_num [taylorScale, bound, Finset.prod_range_succ]

theorem scale_three : taylorScale ^ 4 * (4 * (bound 3 : ℝ)) / 24 ≤ 1 / 2 := by
  norm_num [taylorScale, bound, Finset.prod_range_succ]

end

/-- G2-6, base powers 1, 2 and 3. -/
public theorem proof : Statement :=
  ⟨powerBound_of 1 (by norm_num) scale_one, powerBound_of 2 (by norm_num) scale_two,
    powerBound_of 3 (by norm_num) scale_three⟩

end FivePointEnergy.Tasks.G2.Task_G2_6.Powers123
