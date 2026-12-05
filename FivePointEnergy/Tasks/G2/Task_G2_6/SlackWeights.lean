module

public import FivePointEnergy.TaskStatements.Numerics.G2
public import FivePointEnergy.Tasks.G2.Task_G2_4
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Slack-weighted seventh-derivative bounds for G2-6 (Schwartz v4, §5.5, Lemma 5.6)

Shared support for the scopes `G2-6 · k=4,5,6` and `G2-6 · k=10`.

* `slack_side_bound`: for `α + β ≤ 2L` and `m = α + β`,
  `|a^α b^β| · 2^(min α β + min m (2L - m)) ≤ (1 + a² + b²)^L`. Squaring reduces it to
  `4ab ≤ (a + b)²` and `4r ≤ (1 + r)²`.
* With the term size `|c| / 2^mu`, one quotient-rule step of G2-4 has total child size at most
  `3u` times the parent, where `u` is the differentiated denominator power: the raised child
  gains a factor `2` and the lowered child loses at most what `degreeOK` pays back.
* `polyPow` forms powers of a term list while merging equal monomials, so that the kernel
  evaluates the exact weighted size of `pairBase^k` on its distinct monomials.
* `powerBound_of_slack` turns two kernel checks of weighted sizes into `PowerBound k`, with the
  bound `W · ∏_{j<7} 3(k + j)`.
-/

@[expose] public section

namespace FivePointEnergy.Tasks.G2.Task_G2_6.SlackWeights

open FivePointEnergy.TaskStatements.G2
open FivePointEnergy.TaskStatements.Numerics.G2

/-! ### Products and merges of term lists -/

/-- The product of two monomial terms over the same pair of denominators. -/
def termMul (T U : DerivativeTerm) : DerivativeTerm :=
  ⟨T.coeff * U.coeff, T.exp + U.exp, T.leftPower + U.leftPower, T.rightPower + U.rightPower⟩

def oneTerm : DerivativeTerm := ⟨1, 0, 0, 0⟩

/-- The data identifying like terms. -/
def key (T : DerivativeTerm) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (T.exp 0, T.exp 1, T.exp 2, T.exp 3, T.leftPower, T.rightPower)

/-- A numeric sort key; products with a fixed term shift it by a constant. -/
def keyNum (T : DerivativeTerm) : ℕ :=
  ((((T.exp 0 * 64 + T.exp 1) * 64 + T.exp 2) * 64 + T.exp 3) * 64 + T.leftPower) * 64 +
    T.rightPower

def combineTerms (T U : DerivativeTerm) : DerivativeTerm :=
  ⟨T.coeff + U.coeff, T.exp, T.leftPower, T.rightPower⟩

/-- Merge two lists sorted by `key`, adding like terms. The fuel only guarantees termination;
every fuel value gives a list with the same evaluation. -/
def mergeFuel : ℕ → List DerivativeTerm → List DerivativeTerm → List DerivativeTerm
  | 0, l₁, l₂ => l₁ ++ l₂
  | _ + 1, [], l₂ => l₂
  | _ + 1, T :: l₁, [] => T :: l₁
  | n + 1, T :: l₁, U :: l₂ =>
    if key T = key U then combineTerms T U :: mergeFuel n l₁ l₂
    else if keyNum T < keyNum U then T :: mergeFuel n l₁ (U :: l₂)
    else U :: mergeFuel n (T :: l₁) l₂

def mergeTerms (l₁ l₂ : List DerivativeTerm) : List DerivativeTerm :=
  mergeFuel (l₁.length + l₂.length) l₁ l₂

/-- Multiply a list by a polynomial, merging the partial products. -/
def mulPoly (l : List DerivativeTerm) : List DerivativeTerm → List DerivativeTerm
  | [] => []
  | t :: s => mergeTerms (l.map (termMul · t)) (mulPoly l s)

def polyPow (s : List DerivativeTerm) : ℕ → List DerivativeTerm
  | 0 => [oneTerm]
  | k + 1 => mulPoly (polyPow s k) s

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

theorem eval_combineTerms {T U : DerivativeTerm} (h : key T = key U) (q : Coord 4) :
    (combineTerms T U).eval q = T.eval q + U.eval q := by
  simp only [key, Prod.mk.injEq] at h
  obtain ⟨h0, h1, h2, h3, hL, hR⟩ := h
  have hexp : U.exp = T.exp := funext fun i => by fin_cases i <;> simp [*]
  simp only [DerivativeTerm.eval, combineTerms, hexp, ← hL, ← hR, Int.cast_add]
  ring

theorem evalTerms_mergeFuel (n : ℕ) (l₁ l₂ : List DerivativeTerm) (q : Coord 4) :
    evalTerms (mergeFuel n l₁ l₂) q = evalTerms l₁ q + evalTerms l₂ q := by
  induction n generalizing l₁ l₂ with
  | zero => simp [mergeFuel]
  | succ n ih =>
    cases l₁ with
    | nil => simp [mergeFuel]
    | cons T l₁ =>
      cases l₂ with
      | nil => simp [mergeFuel]
      | cons U l₂ =>
        simp only [mergeFuel]
        split_ifs with h h'
        · simp only [evalTerms_cons, ih, eval_combineTerms h]
          ring
        · simp only [evalTerms_cons, ih]
          ring
        · simp only [evalTerms_cons, ih]
          ring

theorem evalTerms_mergeTerms (l₁ l₂ : List DerivativeTerm) (q : Coord 4) :
    evalTerms (mergeTerms l₁ l₂) q = evalTerms l₁ q + evalTerms l₂ q :=
  evalTerms_mergeFuel _ _ _ _

theorem evalTerms_map_termMul (t : DerivativeTerm) (l : List DerivativeTerm) (q : Coord 4) :
    evalTerms (l.map (termMul · t)) q = evalTerms l q * t.eval q := by
  induction l with
  | nil => simp
  | cons U l ih => simp [ih, eval_termMul, add_mul]

theorem evalTerms_mulPoly (l s : List DerivativeTerm) (q : Coord 4) :
    evalTerms (mulPoly l s) q = evalTerms l q * evalTerms s q := by
  induction s with
  | nil => simp [mulPoly]
  | cons t s ih => rw [mulPoly, evalTerms_mergeTerms, evalTerms_map_termMul, ih,
      evalTerms_cons, mul_add]

theorem evalTerms_polyPow (s : List DerivativeTerm) (k : ℕ) (q : Coord 4) :
    evalTerms (polyPow s k) q = evalTerms s q ^ k := by
  induction k with
  | zero => simp [polyPow, oneTerm, DerivativeTerm.eval]
  | succ k ih => rw [polyPow, evalTerms_mulPoly, ih, pow_succ]

/-! ### The slack exponent and the sharper monomial bound -/

/-- The exponent of the monomial bound on one side, with `m = α + β`. -/
def sideMu (α β L : ℕ) : ℕ := min α β + min (α + β) (2 * L - (α + β))

/-- The exponent of the monomial bound of a term. -/
def mu (T : DerivativeTerm) : ℕ :=
  sideMu (T.exp 0) (T.exp 1) T.leftPower + sideMu (T.exp 2) (T.exp 3) T.rightPower

theorem sideMu_comm (α β L : ℕ) : sideMu α β L = sideMu β α L := by
  unfold sideMu
  rw [min_comm, add_comm α β]

/-- `(a^α b^β)² 4^(min α β) ≤ (a² + b²)^(α + β)`. -/
theorem sq_monomial_le (a b : ℝ) (α β : ℕ) :
    (a ^ α * b ^ β) ^ 2 * 4 ^ min α β ≤ (a ^ 2 + b ^ 2) ^ (α + β) := by
  have hA : 0 ≤ a ^ 2 := sq_nonneg a
  have hB : 0 ≤ b ^ 2 := sq_nonneg b
  have h4 : 4 * (a ^ 2 * b ^ 2) ≤ (a ^ 2 + b ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  rcases le_total α β with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [min_eq_left h]
    calc (a ^ α * b ^ (α + d)) ^ 2 * 4 ^ α = (4 * (a ^ 2 * b ^ 2)) ^ α * (b ^ 2) ^ d := by ring
      _ ≤ ((a ^ 2 + b ^ 2) ^ 2) ^ α * (a ^ 2 + b ^ 2) ^ d := by
          gcongr
          linarith
      _ = (a ^ 2 + b ^ 2) ^ (α + (α + d)) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          ring
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [min_eq_right h]
    calc (a ^ (β + d) * b ^ β) ^ 2 * 4 ^ β = (4 * (a ^ 2 * b ^ 2)) ^ β * (a ^ 2) ^ d := by ring
      _ ≤ ((a ^ 2 + b ^ 2) ^ 2) ^ β * (a ^ 2 + b ^ 2) ^ d := by
          gcongr
          linarith
      _ = (a ^ 2 + b ^ 2) ^ (β + d + β) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          ring

/-- `r^m 4^(min m s) ≤ (1 + r)^(m + s)` for `r ≥ 0`. -/
theorem pow_mul_four_pow_le {r : ℝ} (hr : 0 ≤ r) (m s : ℕ) :
    r ^ m * 4 ^ min m s ≤ (1 + r) ^ (m + s) := by
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (min_le_left m s)
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (min_le_right m s)
  set j := min m s
  have h4 : 4 * r ≤ (1 + r) ^ 2 := by nlinarith [sq_nonneg (1 - r)]
  have h1 : 1 ≤ 1 + r := by linarith
  rw [ha, hb]
  calc r ^ (j + a) * 4 ^ j = (4 * r) ^ j * r ^ a := by ring
    _ ≤ ((1 + r) ^ 2) ^ j * (1 + r) ^ a * 1 := by
        rw [mul_one]
        gcongr
        linarith
    _ ≤ ((1 + r) ^ 2) ^ j * (1 + r) ^ a * (1 + r) ^ b := by
        gcongr
        exact one_le_pow₀ h1
    _ = (1 + r) ^ (j + a + (j + b)) := by
        rw [← pow_mul, ← pow_add, ← pow_add]
        congr 1
        ring

/-- The slack monomial bound on one side. -/
theorem slack_side_bound (a b : ℝ) {α β L : ℕ} (h : α + β ≤ 2 * L) :
    |a ^ α * b ^ β| * 2 ^ sideMu α β L ≤ (1 + a ^ 2 + b ^ 2) ^ L := by
  have hms : α + β + (2 * L - (α + β)) = 2 * L := by omega
  have hx := sq_monomial_le a b α β
  have hr := pow_mul_four_pow_le (add_nonneg (sq_nonneg a) (sq_nonneg b)) (α + β)
    (2 * L - (α + β))
  rw [hms] at hr
  have hsq : (|a ^ α * b ^ β| * 2 ^ sideMu α β L) ^ 2 =
      (a ^ α * b ^ β) ^ 2 * 4 ^ min α β * 4 ^ min (α + β) (2 * L - (α + β)) := by
    rw [mul_pow, sq_abs, sideMu, ← pow_mul, mul_comm _ 2, pow_mul, pow_add]
    norm_num
    ring
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  rw [hsq]
  calc (a ^ α * b ^ β) ^ 2 * 4 ^ min α β * 4 ^ min (α + β) (2 * L - (α + β))
      ≤ (a ^ 2 + b ^ 2) ^ (α + β) * 4 ^ min (α + β) (2 * L - (α + β)) := by gcongr
    _ ≤ (1 + (a ^ 2 + b ^ 2)) ^ (2 * L) := hr
    _ = ((1 + a ^ 2 + b ^ 2) ^ L) ^ 2 := by rw [mul_comm 2 L, pow_mul]; ring

/-- The sharper term bound: `|T.eval q| ≤ |c| / 2^mu T`. -/
theorem abs_eval_le_size {T : DerivativeTerm} (hT : T.degreeOK) (q : Coord 4) :
    |T.eval q| ≤ |(T.coeff : ℝ)| / 2 ^ mu T := by
  obtain ⟨h1, h2⟩ := hT
  have hL := slack_side_bound (q 0) (q 1) h1
  have hR := slack_side_bound (q 2) (q 3) h2
  have hD : 0 < (1 + q 0 ^ 2 + q 1 ^ 2) ^ T.leftPower := by positivity
  have hE : 0 < (1 + q 2 ^ 2 + q 3 ^ 2) ^ T.rightPower := by positivity
  have hP : (0 : ℝ) < 2 ^ mu T := by positivity
  rw [le_div_iff₀ hP]
  unfold DerivativeTerm.eval mu
  rw [Fin.prod_univ_four, abs_div, abs_mul, abs_of_pos (mul_pos hD hE), pow_add]
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hD hE)]
  have hsplit : |q 0 ^ T.exp 0 * q 1 ^ T.exp 1 * q 2 ^ T.exp 2 * q 3 ^ T.exp 3| =
      |q 0 ^ T.exp 0 * q 1 ^ T.exp 1| * |q 2 ^ T.exp 2 * q 3 ^ T.exp 3| := by
    rw [← abs_mul]
    ring_nf
  rw [hsplit]
  have hc := abs_nonneg (T.coeff : ℝ)
  calc |(T.coeff : ℝ)| * (|q 0 ^ T.exp 0 * q 1 ^ T.exp 1| * |q 2 ^ T.exp 2 * q 3 ^ T.exp 3|) *
        (2 ^ sideMu (T.exp 0) (T.exp 1) T.leftPower *
          2 ^ sideMu (T.exp 2) (T.exp 3) T.rightPower)
      = |(T.coeff : ℝ)| *
          ((|q 0 ^ T.exp 0 * q 1 ^ T.exp 1| * 2 ^ sideMu (T.exp 0) (T.exp 1) T.leftPower) *
          (|q 2 ^ T.exp 2 * q 3 ^ T.exp 3| * 2 ^ sideMu (T.exp 2) (T.exp 3) T.rightPower)) := by
        ring
    _ ≤ |(T.coeff : ℝ)| *
          ((1 + q 0 ^ 2 + q 1 ^ 2) ^ T.leftPower * (1 + q 2 ^ 2 + q 3 ^ 2) ^ T.rightPower) := by
        gcongr

/-! ### Exponent bookkeeping for one quotient-rule step -/

theorem sideMu_drop {α β L : ℕ} (h : α + β ≤ 2 * L) :
    α * 2 ^ sideMu α β L ≤ 2 * L * 2 ^ sideMu (α - 1) β L := by
  rcases Nat.eq_zero_or_pos α with rfl | hα
  · simp
  have hpow : ∀ x : ℕ, (2 : ℕ) ^ (x + 1) = 2 * 2 ^ x := fun x => by rw [pow_succ]; ring
  unfold sideMu
  rcases le_or_gt α β with hab | hab <;>
    rcases le_or_gt (α + β) (2 * L - (α + β)) with hms | hms
  · rw [min_eq_left hab, min_eq_left hms, min_eq_left (by omega : α - 1 ≤ β),
      min_eq_left (by omega : α - 1 + β ≤ 2 * L - (α - 1 + β))]
    rw [show α + (α + β) = α - 1 + (α - 1 + β) + 1 + 1 by omega, hpow, hpow]
    have : 4 * α ≤ 2 * L := by omega
    nlinarith [Nat.zero_le (2 ^ (α - 1 + (α - 1 + β)))]
  · rw [min_eq_left hab, min_eq_right hms.le, min_eq_left (by omega : α - 1 ≤ β),
      min_eq_right (by omega : 2 * L - (α - 1 + β) ≤ α - 1 + β)]
    rw [show α - 1 + (2 * L - (α - 1 + β)) = α + (2 * L - (α + β)) by omega]
    have : α ≤ 2 * L := by omega
    nlinarith [Nat.zero_le (2 ^ (α + (2 * L - (α + β))))]
  · rw [min_eq_right hab.le, min_eq_left hms, min_eq_right (by omega : β ≤ α - 1),
      min_eq_left (by omega : α - 1 + β ≤ 2 * L - (α - 1 + β))]
    rw [show β + (α + β) = β + (α - 1 + β) + 1 by omega, hpow]
    have : 2 * α ≤ 2 * L := by omega
    nlinarith [Nat.zero_le (2 ^ (β + (α - 1 + β)))]
  · rw [min_eq_right hab.le, min_eq_right hms.le, min_eq_right (by omega : β ≤ α - 1),
      min_eq_right (by omega : 2 * L - (α - 1 + β) ≤ α - 1 + β)]
    rw [show β + (2 * L - (α - 1 + β)) = β + (2 * L - (α + β)) + 1 by omega, hpow]
    have : α ≤ 4 * L := by omega
    nlinarith [Nat.zero_le (2 ^ (β + (2 * L - (α + β))))]

theorem sideMu_raise {α β L : ℕ} (h : α + β ≤ 2 * L) :
    2 ^ sideMu α β L * 2 ≤ 2 ^ sideMu (α + 1) β (L + 1) := by
  rw [← pow_succ]
  apply Nat.pow_le_pow_right (by norm_num)
  unfold sideMu
  omega

private theorem child_sizes {c : ℤ} {e u μT μ1 μ2 P : ℕ}
    (hA : e * 2 ^ μT ≤ 2 * u * 2 ^ μ1) (hB : 2 ^ μT * 2 ≤ 2 ^ μ2) (hu : u ≤ P) :
    |((c * (e : ℤ) : ℤ) : ℝ)| / 2 ^ μ1 + |((-2 * (u : ℤ) * c : ℤ) : ℝ)| / 2 ^ μ2 ≤
      3 * P * (|(c : ℝ)| / 2 ^ μT) := by
  have hA' : (e : ℝ) * 2 ^ μT ≤ 2 * u * 2 ^ μ1 := by exact_mod_cast hA
  have hB' : (2 : ℝ) ^ μT * 2 ≤ 2 ^ μ2 := by exact_mod_cast hB
  have hu' : (u : ℝ) ≤ P := by exact_mod_cast hu
  have hc := abs_nonneg (c : ℝ)
  have h1 : (0 : ℝ) < 2 ^ μ1 := by positivity
  have hT : (0 : ℝ) < 2 ^ μT := by positivity
  have e1 : |((c * (e : ℤ) : ℤ) : ℝ)| / 2 ^ μ1 ≤ 2 * u * (|(c : ℝ)| / 2 ^ μT) := by
    rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast, div_le_iff₀ h1]
    rw [show 2 * (u : ℝ) * (|(c : ℝ)| / 2 ^ μT) * 2 ^ μ1 =
      |(c : ℝ)| * (2 * u * 2 ^ μ1) / 2 ^ μT by ring, le_div_iff₀ hT]
    nlinarith [mul_le_mul_of_nonneg_left hA' hc]
  have e2 : |((-2 * (u : ℤ) * c : ℤ) : ℝ)| / 2 ^ μ2 ≤ u * (|(c : ℝ)| / 2 ^ μT) := by
    have : |((-2 * (u : ℤ) * c : ℤ) : ℝ)| = 2 * u * |(c : ℝ)| := by
      push_cast
      rw [abs_mul, abs_mul, abs_neg, abs_two, Nat.abs_cast]
    rw [this]
    calc 2 * (u : ℝ) * |(c : ℝ)| / 2 ^ μ2 ≤ 2 * u * |(c : ℝ)| / (2 ^ μT * 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hB'
      _ = u * (|(c : ℝ)| / 2 ^ μT) := by field_simp
  have hs : (0 : ℝ) ≤ |(c : ℝ)| / 2 ^ μT := by positivity
  nlinarith

/-! ### Weighted sizes and the degree invariant -/

/-- A term is degree-controlled or zero, with both denominator powers at most `P`. -/
def GoodTerm (P : ℕ) (T : DerivativeTerm) : Prop :=
  (T.coeff = 0 ∨ T.degreeOK) ∧ T.leftPower ≤ P ∧ T.rightPower ≤ P

def Good (P : ℕ) (terms : List DerivativeTerm) : Prop := ∀ T ∈ terms, GoodTerm P T

/-- The slack-weighted size of a term list. -/
noncomputable def slackWeight (l : List DerivativeTerm) : ℝ :=
  (l.map fun T => |(T.coeff : ℝ)| / 2 ^ mu T).sum

/-- The same size as an exact rational, for evaluation by the kernel. -/
def slackWeightQ (l : List DerivativeTerm) : ℚ :=
  (l.map fun T => (T.coeff.natAbs : ℚ) / 2 ^ mu T).sum

@[simp] theorem slackWeight_nil : slackWeight [] = 0 := rfl

@[simp] theorem slackWeight_cons (T : DerivativeTerm) (l : List DerivativeTerm) :
    slackWeight (T :: l) = |(T.coeff : ℝ)| / 2 ^ mu T + slackWeight l := by
  simp [slackWeight]

@[simp] theorem slackWeight_append (s t : List DerivativeTerm) :
    slackWeight (s ++ t) = slackWeight s + slackWeight t := by
  simp [slackWeight]

theorem slackWeightQ_cast (l : List DerivativeTerm) : (slackWeightQ l : ℝ) = slackWeight l := by
  induction l with
  | nil => simp [slackWeightQ]
  | cons T l ih =>
    rw [slackWeight_cons, ← ih]
    simp only [slackWeightQ, List.map_cons, List.sum_cons]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]

theorem step_size {P : ℕ} {T : DerivativeTerm} (hT : GoodTerm P T) (i : Fin 4) :
    Good (P + 1) (T.step i) ∧
      slackWeight (T.step i) ≤ 3 * P * (|(T.coeff : ℝ)| / 2 ^ mu T) := by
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
      have h1' : T.exp 1 + T.exp 0 ≤ 2 * T.leftPower := by omega
      have h2' : T.exp 3 + T.exp 2 ≤ 2 * T.rightPower := by omega
      simp only [DerivativeTerm.step, slackWeight_cons, slackWeight_nil, add_zero]
      fin_cases i
      · refine child_sizes (u := T.leftPower) ?_ ?_ hTL <;>
          simp only [mu, Function.update_apply] <;> norm_num <;> rw [pow_add, pow_add]
        · nlinarith [sideMu_drop h1, Nat.zero_le (2 ^ sideMu (T.exp 2) (T.exp 3) T.rightPower)]
        · nlinarith [sideMu_raise h1, Nat.zero_le (2 ^ sideMu (T.exp 2) (T.exp 3) T.rightPower)]
      · refine child_sizes (u := T.leftPower) ?_ ?_ hTL <;>
          simp only [mu, Function.update_apply] <;> norm_num <;>
          rw [sideMu_comm (T.exp 0), sideMu_comm (T.exp 0), pow_add, pow_add]
        · nlinarith [sideMu_drop h1', Nat.zero_le (2 ^ sideMu (T.exp 2) (T.exp 3) T.rightPower)]
        · nlinarith [sideMu_raise h1', Nat.zero_le (2 ^ sideMu (T.exp 2) (T.exp 3) T.rightPower)]
      · refine child_sizes (u := T.rightPower) ?_ ?_ hTR <;>
          simp only [mu, Function.update_apply] <;> norm_num <;> rw [pow_add, pow_add]
        · nlinarith [sideMu_drop h2, Nat.zero_le (2 ^ sideMu (T.exp 0) (T.exp 1) T.leftPower)]
        · nlinarith [sideMu_raise h2, Nat.zero_le (2 ^ sideMu (T.exp 0) (T.exp 1) T.leftPower)]
      · refine child_sizes (u := T.rightPower) ?_ ?_ hTR <;>
          simp only [mu, Function.update_apply] <;> norm_num <;>
          rw [sideMu_comm (T.exp 2), sideMu_comm (T.exp 2), pow_add, pow_add]
        · nlinarith [sideMu_drop h2', Nat.zero_le (2 ^ sideMu (T.exp 0) (T.exp 1) T.leftPower)]
        · nlinarith [sideMu_raise h2', Nat.zero_le (2 ^ sideMu (T.exp 0) (T.exp 1) T.leftPower)]

theorem flatMap_step_size {P : ℕ} {terms : List DerivativeTerm} (h : Good P terms) (i : Fin 4) :
    Good (P + 1) (terms.flatMap fun T => T.step i) ∧
      slackWeight (terms.flatMap fun T => T.step i) ≤ 3 * P * slackWeight terms := by
  induction terms with
  | nil => exact ⟨fun _ hT => by simp at hT, by simp⟩
  | cons T terms ih =>
    have hT : GoodTerm P T := h T (by simp)
    have hrest : Good P terms := fun U hU => h U (by simp [hU])
    obtain ⟨hg, hw⟩ := step_size hT i
    obtain ⟨hg', hw'⟩ := ih hrest
    refine ⟨?_, ?_⟩
    · intro U hU
      rw [List.flatMap_cons, List.mem_append] at hU
      rcases hU with hU | hU
      · exact hg U hU
      · exact hg' U hU
    · rw [List.flatMap_cons, slackWeight_append, slackWeight_cons]
      linarith

/-- A derivative word of length `m` multiplies the size by at most `∏_{j<m} 3(P + j)`. -/
theorem deriveTerms_size (word : List (Fin 4)) : ∀ {P : ℕ} {terms : List DerivativeTerm},
    Good P terms → Good (P + word.length) (deriveTerms word terms) ∧
      slackWeight (deriveTerms word terms) ≤
        slackWeight terms * ∏ j ∈ Finset.range word.length, (3 * (P + j) : ℝ) := by
  induction word with
  | nil => exact fun h => ⟨h, by simp [deriveTerms]⟩
  | cons i word ih =>
    intro P terms h
    obtain ⟨hg, hw⟩ := flatMap_step_size h i
    obtain ⟨hg', hw'⟩ := ih hg
    have hstep : deriveTerms (i :: word) terms =
        deriveTerms word (terms.flatMap fun T => T.step i) := rfl
    have hprod : ∏ j ∈ Finset.range word.length, (3 * ((P + 1 : ℕ) + j) : ℝ) =
        ∏ j ∈ Finset.range word.length, (3 * (P + (j + 1 : ℕ)) : ℝ) :=
      Finset.prod_congr rfl fun j _ => by push_cast; ring
    have hnn : 0 ≤ ∏ j ∈ Finset.range word.length, (3 * ((P + 1 : ℕ) + j) : ℝ) :=
      Finset.prod_nonneg fun j _ => by positivity
    have hs0 : 0 ≤ slackWeight terms := by
      unfold slackWeight
      exact List.sum_nonneg fun x hx => by
        obtain ⟨T, -, rfl⟩ := List.mem_map.mp hx
        positivity
    rw [hstep, List.length_cons]
    refine ⟨by rw [show P + (word.length + 1) = P + 1 + word.length by ring]; exact hg', ?_⟩
    rw [Finset.prod_range_succ', ← hprod]
    calc slackWeight (deriveTerms word (terms.flatMap fun T => T.step i))
        ≤ slackWeight (terms.flatMap fun T => T.step i) *
            ∏ j ∈ Finset.range word.length, (3 * ((P + 1 : ℕ) + j) : ℝ) := hw'
      _ ≤ 3 * P * slackWeight terms *
            ∏ j ∈ Finset.range word.length, (3 * ((P + 1 : ℕ) + j) : ℝ) :=
          mul_le_mul_of_nonneg_right hw hnn
      _ = slackWeight terms * ((∏ j ∈ Finset.range word.length,
            (3 * ((P + 1 : ℕ) + j) : ℝ)) * (3 * (P + ((0 : ℕ) : ℝ)))) := by
          push_cast
          ring

theorem abs_evalTerms_le_slack {P : ℕ} {terms : List DerivativeTerm} (h : Good P terms)
    (q : Coord 4) : |evalTerms terms q| ≤ slackWeight terms := by
  induction terms with
  | nil => simp
  | cons T terms ih =>
    rw [evalTerms_cons, slackWeight_cons]
    have hT := (h T (by simp)).1
    have hrest : Good P terms := fun U hU => h U (by simp [hU])
    have hT' : |T.eval q| ≤ |(T.coeff : ℝ)| / 2 ^ mu T := by
      rcases hT with hc | hd
      · simp [DerivativeTerm.eval, hc]
      · exact abs_eval_le_size hd q
    calc |T.eval q + evalTerms terms q| ≤ |T.eval q| + |evalTerms terms q| := abs_add_le _ _
      _ ≤ |(T.coeff : ℝ)| / 2 ^ mu T + slackWeight terms := add_le_add hT' (ih hrest)

/-- Every mixed partial of a list with the invariant is bounded uniformly in the word. -/
theorem abs_mixedPartial_le_slack {P : ℕ} {terms : List DerivativeTerm} (h : Good P terms)
    {m : ℕ} (I : Fin m → Fin 4) (q : Coord 4) :
    |mixedPartial I (evalTerms terms) q| ≤
      slackWeight terms * ∏ j ∈ Finset.range m, (3 * (P + j) : ℝ) := by
  rw [Task_G2_4.proof.iteratedCorrect m I terms q]
  obtain ⟨hg, hw⟩ := deriveTerms_size (List.ofFn I) h
  rw [List.length_ofFn] at hw
  exact (abs_evalTerms_le_slack hg q).trans hw

/-! ### The invariant for merged powers -/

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

theorem goodTerm_combine {P : ℕ} {T U : DerivativeTerm} (h : key T = key U)
    (hT : GoodTerm P T) (hU : GoodTerm P U) : GoodTerm P (combineTerms T U) := by
  simp only [key, Prod.mk.injEq] at h
  obtain ⟨h0, h1, h2, h3, hL, hR⟩ := h
  obtain ⟨hT0, hTL, hTR⟩ := hT
  obtain ⟨hU0, -, -⟩ := hU
  refine ⟨?_, hTL, hTR⟩
  rcases hT0 with hc | hd
  · rcases hU0 with hc' | hd'
    · exact .inl (by simp [combineTerms, hc, hc'])
    · obtain ⟨d1, d2⟩ := hd'
      exact .inr ⟨by simp only [combineTerms]; omega, by simp only [combineTerms]; omega⟩
  · exact .inr hd

theorem good_mergeFuel {P : ℕ} (n : ℕ) {l₁ l₂ : List DerivativeTerm} (h₁ : Good P l₁)
    (h₂ : Good P l₂) : Good P (mergeFuel n l₁ l₂) := by
  induction n generalizing l₁ l₂ with
  | zero =>
    intro T hT
    rcases List.mem_append.mp hT with hT | hT
    · exact h₁ T hT
    · exact h₂ T hT
  | succ n ih =>
    cases l₁ with
    | nil => simpa [mergeFuel] using h₂
    | cons T l₁ =>
      cases l₂ with
      | nil => simpa [mergeFuel] using h₁
      | cons U l₂ =>
        have hT : GoodTerm P T := h₁ T (by simp)
        have hU : GoodTerm P U := h₂ U (by simp)
        have hl₁ : Good P l₁ := fun V hV => h₁ V (by simp [hV])
        have hl₂ : Good P l₂ := fun V hV => h₂ V (by simp [hV])
        simp only [mergeFuel]
        split_ifs with hk hc
        · intro V hV
          rcases List.mem_cons.mp hV with rfl | hV
          · exact goodTerm_combine hk hT hU
          · exact ih hl₁ hl₂ V hV
        · intro V hV
          rcases List.mem_cons.mp hV with rfl | hV
          · exact hT
          · exact ih hl₁ h₂ V hV
        · intro V hV
          rcases List.mem_cons.mp hV with rfl | hV
          · exact hU
          · exact ih h₁ hl₂ V hV

theorem good_mulPoly {P Q : ℕ} {l : List DerivativeTerm} (hl : Good P l) :
    ∀ {s : List DerivativeTerm}, Good Q s → Good (P + Q) (mulPoly l s)
  | [], _ => fun _ hT => by simp [mulPoly] at hT
  | t :: s, hs => by
    have ht : GoodTerm Q t := hs t (by simp)
    have hs' : Good Q s := fun V hV => hs V (by simp [hV])
    refine good_mergeFuel _ ?_ (good_mulPoly hl hs')
    intro V hV
    obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hV
    exact goodTerm_termMul (hl U hU) ht

theorem good_polyPow {s : List DerivativeTerm} (hs : Good 1 s) (k : ℕ) :
    Good k (polyPow s k) := by
  induction k with
  | zero =>
    intro T hT
    simp only [polyPow, List.mem_singleton] at hT
    subst hT
    exact ⟨.inr ⟨by simp [oneTerm], by simp [oneTerm]⟩, by simp [oneTerm], by simp [oneTerm]⟩
  | succ k ih => exact good_mulPoly ih hs

/-! ### The two point-pair potentials -/

/-- `pairBase = 4 (1 + 2ac + 2bd + (a² + b²)(c² + d²)) / (D₁ D₂)` as seven terms. -/
def pairTerms : List DerivativeTerm :=
  [⟨4, ![0, 0, 0, 0], 1, 1⟩, ⟨8, ![1, 0, 1, 0], 1, 1⟩, ⟨8, ![0, 1, 0, 1], 1, 1⟩,
    ⟨4, ![2, 0, 2, 0], 1, 1⟩, ⟨4, ![2, 0, 0, 2], 1, 1⟩, ⟨4, ![0, 2, 2, 0], 1, 1⟩,
    ⟨4, ![0, 2, 0, 2], 1, 1⟩]

/-- `northBase = 4 (a² + b²) / D₁` as two terms in the first pair of coordinates. -/
def northTerms : List DerivativeTerm :=
  [⟨4, ![2, 0, 0, 0], 1, 0⟩, ⟨4, ![0, 2, 0, 0], 1, 0⟩]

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
        (evalTerms (polyPow northTerms k)) (embed q) := by
  have hfun : northPower k = evalTerms (polyPow northTerms k) ∘ embed := by
    funext p
    simp only [Function.comp_apply, evalTerms_polyPow, evalTerms_northTerms_embed, northPower]
  unfold mixedPartial
  rw [hfun, ContinuousLinearMap.iteratedFDeriv_comp_right embed
    (Task_G2_4.contDiff_evalTerms _) q le_top]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, embed_coordDirection]

/-! ### The criterion -/

/-- The seven step factors `∏_{j<7} 3(k + j)`. -/
def growth (k : ℕ) : ℕ := ∏ j ∈ Finset.range 7, 3 * (k + j)

theorem growth_cast (k : ℕ) :
    ((growth k : ℕ) : ℝ) = ∏ j ∈ Finset.range 7, (3 * (k + j) : ℝ) := by
  simp [growth]

theorem pair_slack_le (k : ℕ) {W : ℚ} (hW : slackWeightQ (polyPow pairTerms k) ≤ W)
    (I : Fin 7 → Fin 4) (q : Coord 4) :
    |mixedPartial I (pairPower k) q| ≤ (W : ℝ) * growth k := by
  have hfun : pairPower k = evalTerms (polyPow pairTerms k) := by
    funext p
    rw [evalTerms_polyPow, evalTerms_pairTerms]
    rfl
  rw [hfun, growth_cast]
  refine (abs_mixedPartial_le_slack (good_polyPow good_pairTerms k) I q).trans ?_
  gcongr
  rw [← slackWeightQ_cast]
  exact_mod_cast hW

theorem north_slack_le (k : ℕ) {W : ℚ} (hW : slackWeightQ (polyPow northTerms k) ≤ W)
    (I : Fin 7 → Fin 2) (q : Coord 2) :
    |mixedPartial I (northPower k) q| ≤ (W : ℝ) * growth k := by
  rw [mixedPartial_northPower, growth_cast]
  refine (abs_mixedPartial_le_slack (good_polyPow good_northTerms k) _ (embed q)).trans ?_
  gcongr
  rw [← slackWeightQ_cast]
  exact_mod_cast hW

/-- Two kernel checks of weighted sizes and the scaled inequality give `PowerBound k`. -/
theorem powerBound_of_slack (k : ℕ) {W : ℚ} (hW₀ : 0 ≤ W)
    (hpair : slackWeightQ (polyPow pairTerms k) ≤ W)
    (hnorth : slackWeightQ (polyPow northTerms k) ≤ W)
    (hscale : if k = 10 then taylorScale ^ 4 * (4 * ((W : ℝ) * growth k)) / 24 / 32 ≤ 37643
      else taylorScale ^ 4 * (4 * ((W : ℝ) * growth k)) / 24 ≤ 1 / 2) : PowerBound k :=
  ⟨(W : ℝ) * growth k, by positivity, pair_slack_le k hpair, north_slack_le k hnorth, hscale⟩

end FivePointEnergy.Tasks.G2.Task_G2_6.SlackWeights
