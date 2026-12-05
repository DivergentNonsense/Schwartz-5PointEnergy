module

public import FivePointEnergy.TaskStatements.G2
public import FivePointEnergy.Tasks.G2.Task_G2_4
public import FivePointEnergy.Tasks.G2.Task_G2_6.Powers123
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # G2-N: exact mixed partials of rational terms at the centre points

A `DerivativeTerm` list `L` on `Coord 4` has mixed partials
`mixedPartial I (evalTerms L) y = evalTerms (deriveTerms (List.ofFn I) L) y` (G2-4). At the
points used by the local energy, every coordinate is `0`, `±1` or `±√3/3`, and both
denominators are `2`, `4/3` or `1`. This file evaluates the derived list there exactly.

* `pderive` applies the quotient-rule steps of G2-4 but drops, before each step, the terms that
  cannot contribute at a point vanishing on the coordinates `z`. A term is dropped when its
  coefficient is zero, or when it carries more powers of a vanishing coordinate than the rest of
  the word can remove (`deadB`). `evalTerms_pderive` shows that the value is unchanged.
* `listI` evaluates a list in `ℤ[√3]` with the common factor `K = 4^(2Λ) · 3^Ξ`; `listI_sound`
  gives `K · evalTerms L y = A + B √3`. Only integer arithmetic is used, so the kernel can
  evaluate it.
-/

@[expose] public section

open scoped BigOperators

namespace FivePointEnergy.Tasks.G2.Task_G2_N

open FivePointEnergy.TaskStatements.G2
open FivePointEnergy.Tasks.G2.Task_G2_6.Powers123 (evalTerms_nil evalTerms_cons evalTerms_append)

/-! ### Pruned derivation -/

/-- `T` cannot contribute at a point vanishing on the coordinates `z` once the word `rest` has
been applied: its coefficient is zero, or it carries more powers of a vanishing coordinate than
`rest` can remove. -/
def deadB (z : Fin 4 → Bool) (rest : List (Fin 4)) (T : DerivativeTerm) : Bool :=
  T.coeff == 0 || (z 0 && decide (rest.count 0 < T.exp 0)) ||
    (z 1 && decide (rest.count 1 < T.exp 1)) || (z 2 && decide (rest.count 2 < T.exp 2)) ||
    (z 3 && decide (rest.count 3 < T.exp 3))

/-- The derivation of G2-4 along a word, dropping dead terms before every step and at the end. -/
def pderive (z : Fin 4 → Bool) : List (Fin 4) → List DerivativeTerm → List DerivativeTerm
  | [], L => L.filter fun T => !deadB z [] T
  | j :: w, L => pderive z w ((L.filter fun T => !deadB z (j :: w) T).flatMap fun T => T.step j)

theorem deadB_iff {z : Fin 4 → Bool} {rest : List (Fin 4)} {T : DerivativeTerm} :
    deadB z rest T = true ↔ T.coeff = 0 ∨ ∃ i, z i = true ∧ rest.count i < T.exp i := by
  simp only [deadB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ((((h | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    exacts [Or.inl h, Or.inr ⟨0, h1, h2⟩, Or.inr ⟨1, h1, h2⟩, Or.inr ⟨2, h1, h2⟩,
      Or.inr ⟨3, h1, h2⟩]
  · rintro (h | ⟨i, h1, h2⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · fin_cases i
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h1, h2⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨h1, h2⟩))
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr ⟨h1, h2⟩

/-- A dead term stays dead under one step. -/
theorem deadB_step {z : Fin 4 → Bool} {j : Fin 4} {w : List (Fin 4)} {T : DerivativeTerm}
    (h : deadB z (j :: w) T = true) : ∀ U ∈ T.step j, deadB z w U = true := by
  intro U hU
  rw [deadB_iff] at h ⊢
  simp only [DerivativeTerm.step, List.mem_cons, List.not_mem_nil, or_false] at hU
  rcases h with h | ⟨i, hz, hlt⟩
  · left
    rcases hU with rfl | rfl <;> simp [h]
  · right
    refine ⟨i, hz, ?_⟩
    rw [List.count_cons] at hlt
    by_cases hij : j = i
    · subst hij
      simp only [beq_self_eq_true, ite_true] at hlt
      rcases hU with rfl | rfl <;> simp only [Function.update_self] <;> omega
    · have hne : (j == i) = false := beq_eq_false_iff_ne.mpr hij
      simp only [hne, Bool.false_eq_true, ite_false, add_zero] at hlt
      rcases hU with rfl | rfl <;> simp only [Function.update_of_ne (Ne.symm hij)] <;> exact hlt

theorem deriveTerms_append (w : List (Fin 4)) (L₁ L₂ : List DerivativeTerm) :
    deriveTerms w (L₁ ++ L₂) = deriveTerms w L₁ ++ deriveTerms w L₂ := by
  induction w generalizing L₁ L₂ with
  | nil => rfl
  | cons j w ih =>
    show deriveTerms w ((L₁ ++ L₂).flatMap _) =
      deriveTerms w (L₁.flatMap _) ++ deriveTerms w (L₂.flatMap _)
    rw [List.flatMap_append, ih]

theorem deriveTerms_cons_eq (j : Fin 4) (w : List (Fin 4)) (L : List DerivativeTerm) :
    deriveTerms (j :: w) L = deriveTerms w (L.flatMap fun T => T.step j) := rfl

/-- A dead term vanishes at a point that vanishes on `z`. -/
theorem eval_dead {z : Fin 4 → Bool} {y : Coord 4} (hy : ∀ i, z i = true → y i = 0)
    {T : DerivativeTerm} (h : deadB z [] T = true) : T.eval y = 0 := by
  rw [deadB_iff] at h
  unfold DerivativeTerm.eval
  rcases h with h | ⟨i, hz, hlt⟩
  · simp [h]
  · have hzero : ∏ k : Fin 4, y k ^ T.exp k = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [hy i hz]; exact zero_pow (by simp at hlt; omega))
    rw [hzero]
    simp

/-- A list of dead terms contributes nothing after the remaining word. -/
theorem evalTerms_deriveTerms_dead {z : Fin 4 → Bool} {y : Coord 4}
    (hy : ∀ i, z i = true → y i = 0) :
    ∀ (w : List (Fin 4)) (M : List DerivativeTerm), (∀ U ∈ M, deadB z w U = true) →
      evalTerms (deriveTerms w M) y = 0
  | [], M, hM => by
    show evalTerms M y = 0
    induction M with
    | nil => rfl
    | cons U M ih =>
      rw [evalTerms_cons, eval_dead hy (hM U (by simp)), ih fun V hV => hM V (by simp [hV]),
        add_zero]
  | j :: w, M, hM => by
    rw [deriveTerms_cons_eq]
    refine evalTerms_deriveTerms_dead hy w _ fun U hU => ?_
    obtain ⟨T, hT, hU⟩ := List.mem_flatMap.mp hU
    exact deadB_step (hM T hT) U hU

/-- Dropping the dead terms of a list does not change the value after the word. -/
theorem evalTerms_filter_alive {z : Fin 4 → Bool} {y : Coord 4}
    (hy : ∀ i, z i = true → y i = 0) (w : List (Fin 4)) (L : List DerivativeTerm) :
    evalTerms (deriveTerms w (L.filter fun T => !deadB z w T)) y =
      evalTerms (deriveTerms w L) y := by
  induction L with
  | nil => rfl
  | cons T L ih =>
    have hR : evalTerms (deriveTerms w (T :: L)) y =
        evalTerms (deriveTerms w [T]) y + evalTerms (deriveTerms w L) y := by
      rw [show T :: L = [T] ++ L from rfl, deriveTerms_append, evalTerms_append]
    rw [hR, List.filter_cons]
    by_cases hT : deadB z w T = true
    · simp only [hT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [ih, evalTerms_deriveTerms_dead hy w [T] (by simpa using hT), zero_add]
    · rw [Bool.not_eq_true] at hT
      simp only [hT, Bool.not_false, ↓reduceIte]
      rw [show T :: List.filter (fun T => !deadB z w T) L =
        [T] ++ List.filter (fun T => !deadB z w T) L from rfl, deriveTerms_append,
        evalTerms_append, ih]

/-- The pruned derivation has the value of the full derivation at points vanishing on `z`. -/
theorem evalTerms_pderive {z : Fin 4 → Bool} {y : Coord 4} (hy : ∀ i, z i = true → y i = 0) :
    ∀ (w : List (Fin 4)) (L : List DerivativeTerm),
      evalTerms (pderive z w L) y = evalTerms (deriveTerms w L) y
  | [], L => evalTerms_filter_alive hy [] L
  | j :: w, L => by
    rw [pderive, evalTerms_pderive hy w, ← evalTerms_filter_alive hy (j :: w) L]
    rfl

/-! ### Integer evaluation at the centre points -/

/-- A point `y` with `y i = s i * ρ i`, where `ρ i = √3/3` if `irr i` and `1` otherwise, and
with denominators `1 + y 0^2 + y 1^2 = 4 / nL`, `1 + y 2^2 + y 3^2 = 4 / nR`. -/
structure CPoint where
  s : Fin 4 → ℤ
  irr : Fin 4 → Bool
  nL : ℕ
  nR : ℕ

/-- The total power of the coordinates of the form `±√3/3`. -/
def CPoint.irrExp (p : CPoint) (T : DerivativeTerm) : ℕ :=
  (if p.irr 0 then T.exp 0 else 0) + (if p.irr 1 then T.exp 1 else 0) +
    (if p.irr 2 then T.exp 2 else 0) + (if p.irr 3 then T.exp 3 else 0)

/-- `K · T.eval y` as `(A, B)` meaning `A + B √3`, with `K = 4^(2Λ) · 3^Ξ`; `none` when the
denominator powers do not fit under `K`. -/
def termI (p : CPoint) (Λ Ξ : ℕ) (T : DerivativeTerm) : Option (ℤ × ℤ) :=
  if T.leftPower ≤ Λ ∧ T.rightPower ≤ Λ ∧ (p.irrExp T + 1) / 2 ≤ Ξ then
    let v : ℤ := T.coeff * (p.s 0 ^ T.exp 0 * p.s 1 ^ T.exp 1 * p.s 2 ^ T.exp 2 * p.s 3 ^ T.exp 3) *
      ((p.nL ^ T.leftPower * 4 ^ (Λ - T.leftPower) * p.nR ^ T.rightPower *
        4 ^ (Λ - T.rightPower) * 3 ^ (Ξ - (p.irrExp T + 1) / 2) : ℕ) : ℤ)
    some (if p.irrExp T % 2 = 0 then (v, 0) else (0, v))
  else none

/-- `K · evalTerms L y` as `(A, B)`, or `none`. -/
def listI (p : CPoint) (Λ Ξ : ℕ) : List DerivativeTerm → Option (ℤ × ℤ)
  | [] => some (0, 0)
  | T :: L =>
    match termI p Λ Ξ T, listI p Λ Ξ L with
    | some a, some b => some (a.1 + b.1, a.2 + b.2)
    | _, _ => none

noncomputable section

/-- The irrational factor of a coordinate. -/
def CPoint.ρ (p : CPoint) (i : Fin 4) : ℝ := if p.irr i then Real.sqrt 3 / 3 else 1

/-- `p` describes the point `y`. -/
def CPoint.Realizes (p : CPoint) (y : Coord 4) : Prop :=
  (∀ i, y i = p.s i * p.ρ i) ∧ 0 < p.nL ∧ 0 < p.nR ∧
    1 + y 0 ^ 2 + y 1 ^ 2 = 4 / p.nL ∧ 1 + y 2 ^ 2 + y 3 ^ 2 = 4 / p.nR

theorem rho_pow (p : CPoint) (i : Fin 4) (e : ℕ) :
    p.ρ i ^ e = (Real.sqrt 3 / 3) ^ (if p.irr i then e else 0) := by
  unfold CPoint.ρ
  split_ifs <;> simp

theorem prod_rho (p : CPoint) (T : DerivativeTerm) :
    ∏ i, p.ρ i ^ T.exp i = (Real.sqrt 3 / 3) ^ p.irrExp T := by
  simp only [Fin.prod_univ_four, rho_pow, CPoint.irrExp, pow_add]

theorem three_pow_mul (E Ξ : ℕ) (h : (E + 1) / 2 ≤ Ξ) :
    (3 : ℝ) ^ Ξ * (Real.sqrt 3 / 3) ^ E =
      3 ^ (Ξ - (E + 1) / 2) * (if E % 2 = 0 then 1 else Real.sqrt 3) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : (Real.sqrt 3 / 3) ^ 2 = 1 / 3 := by rw [div_pow, h3]; norm_num
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' E
  · have hk : (2 * k + 1) / 2 = k := by omega
    have hpar : (2 * k) % 2 = 0 := by omega
    rw [hk] at h ⊢
    simp only [hpar, ↓reduceIte, mul_one]
    rw [pow_mul, hsq, one_div, inv_pow]
    conv_lhs => rw [← Nat.sub_add_cancel h, pow_add]
    field_simp
  · have hk : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have hpar : (2 * k + 1) % 2 = 1 := by omega
    rw [hk] at h ⊢
    simp only [hpar, one_ne_zero, ↓reduceIte]
    rw [pow_succ, pow_mul, hsq, one_div, inv_pow]
    conv_lhs => rw [← Nat.sub_add_cancel h, pow_add]
    field_simp
    ring

theorem termI_sound {p : CPoint} {y : Coord 4} (hp : p.Realizes y) {Λ Ξ : ℕ}
    {T : DerivativeTerm} {a : ℤ × ℤ} (h : termI p Λ Ξ T = some a) :
    ((4 : ℝ) ^ (2 * Λ) * 3 ^ Ξ) * T.eval y = a.1 + a.2 * Real.sqrt 3 := by
  obtain ⟨hy, hL0, hR0, hL, hR⟩ := hp
  unfold termI at h
  by_cases hb : T.leftPower ≤ Λ ∧ T.rightPower ≤ Λ ∧ (p.irrExp T + 1) / 2 ≤ Ξ
  swap
  · simp [hb] at h
  simp only [hb, and_self, ↓reduceIte, Option.some.injEq] at h
  subst h
  obtain ⟨hl, hr, hE⟩ := hb
  have hprod : ∏ i, y i ^ T.exp i =
      ((p.s 0 ^ T.exp 0 * p.s 1 ^ T.exp 1 * p.s 2 ^ T.exp 2 * p.s 3 ^ T.exp 3 : ℤ) : ℝ) *
        (Real.sqrt 3 / 3) ^ p.irrExp T := by
    rw [← prod_rho]
    simp only [hy, mul_pow, Finset.prod_mul_distrib, Fin.prod_univ_four]
    push_cast
    ring
  have hK : (4 : ℝ) ^ (2 * Λ) =
      4 ^ T.leftPower * 4 ^ (Λ - T.leftPower) * (4 ^ T.rightPower * 4 ^ (Λ - T.rightPower)) := by
    rw [← pow_add, ← pow_add, ← pow_add, Nat.add_sub_cancel' hl, Nat.add_sub_cancel' hr, two_mul]
  have h3 := three_pow_mul (p.irrExp T) Ξ hE
  have hnL : (p.nL : ℝ) ^ T.leftPower ≠ 0 := pow_ne_zero _ (by exact_mod_cast hL0.ne')
  have hnR : (p.nR : ℝ) ^ T.rightPower ≠ 0 := pow_ne_zero _ (by exact_mod_cast hR0.ne')
  have h4L : (4 : ℝ) ^ T.leftPower ≠ 0 := by positivity
  have h4R : (4 : ℝ) ^ T.rightPower ≠ 0 := by positivity
  have key : ((4 : ℝ) ^ (2 * Λ) * 3 ^ Ξ) * T.eval y =
      (T.coeff : ℝ) * ((p.s 0 ^ T.exp 0 * p.s 1 ^ T.exp 1 * p.s 2 ^ T.exp 2 *
        p.s 3 ^ T.exp 3 : ℤ) : ℝ) * ((p.nL : ℝ) ^ T.leftPower * 4 ^ (Λ - T.leftPower) *
          (p.nR : ℝ) ^ T.rightPower * 4 ^ (Λ - T.rightPower)) *
        ((3 : ℝ) ^ Ξ * (Real.sqrt 3 / 3) ^ p.irrExp T) := by
    unfold DerivativeTerm.eval
    rw [hprod, hL, hR, hK, div_pow (4 : ℝ) (p.nL : ℝ) T.leftPower,
      div_pow (4 : ℝ) (p.nR : ℝ) T.rightPower]
    field_simp
  rw [key, h3]
  split_ifs <;> push_cast <;> ring

theorem listI_sound {p : CPoint} {y : Coord 4} (hp : p.Realizes y) {Λ Ξ : ℕ} :
    ∀ {L : List DerivativeTerm} {a : ℤ × ℤ}, listI p Λ Ξ L = some a →
      ((4 : ℝ) ^ (2 * Λ) * 3 ^ Ξ) * evalTerms L y = a.1 + a.2 * Real.sqrt 3
  | [], a, h => by
    simp only [listI, Option.some.injEq] at h
    subst h
    simp
  | T :: L, a, h => by
    unfold listI at h
    split at h
    · rename_i b c hb hc
      simp only [Option.some.injEq] at h
      subst h
      rw [evalTerms_cons, mul_add, termI_sound hp hb, listI_sound hp hc]
      push_cast
      ring
    · simp at h

/-- The mixed partial of a term list at a centre point, from the pruned integer evaluation. -/
theorem mixedPartial_centre {m : ℕ} (I : Fin m → Fin 4) (L : List DerivativeTerm)
    {z : Fin 4 → Bool} {p : CPoint} {y : Coord 4} (hp : p.Realizes y)
    (hz : ∀ i, z i = true → y i = 0) {Λ Ξ : ℕ} {a : ℤ × ℤ}
    (h : listI p Λ Ξ (pderive z (List.ofFn I) L) = some a) :
    ((4 : ℝ) ^ (2 * Λ) * 3 ^ Ξ) * mixedPartial I (evalTerms L) y = a.1 + a.2 * Real.sqrt 3 := by
  rw [Task_G2_4.iteratedCorrect, ← evalTerms_pderive hz]
  exact listI_sound hp h

end

end FivePointEnergy.Tasks.G2.Task_G2_N
