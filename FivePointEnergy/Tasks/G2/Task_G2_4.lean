module

public import FivePointEnergy.TaskStatements.G2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# G2-4: rational derivative recursion and the universal absolute bound (Schwartz v4 §5.5)

Delivery for `FivePointEnergy.Tasks.G2.Task_G2_4.proof`, target path
`FivePointEnergy/Tasks/G2/Task_G2_4.lean`.

`FivePointEnergy.TaskStatements.G2.G2_4`, the reusable analytic part of Lemma 5.6 and of the §5.5
monomial estimate, for a `DerivativeTerm` `c • ∏ q j ^ e j / (D ^ u • E ^ v)` with
`D = 1 + q 0 ^ 2 + q 1 ^ 2`, `E = 1 + q 2 ^ 2 + q 3 ^ 2`:

* `stepCorrect`: the derivative of the term along the `i`-th coordinate direction is exactly the
  sum of the two terms of `step i` (quotient rule: numerator differentiated, and denominator power
  increased with coefficient `-2u`), equation (58);
* `stepDegree`: the degree constraints `e 0 + e 1 ≤ 2u`, `e 2 + e 3 ≤ 2v` are preserved;
* `termBound`: a term satisfying the constraints is bounded by `|c| / 2 ^ (min e 0 e 1 + min e 2 e 3)`
  on all of `ℝ ^ 4`, equations (59)–(61);
* `iteratedCorrect`: iterating along a word `I` gives the recursion `deriveTerms (List.ofFn I)`.

Only the statement file's definitions are used; the task is independent of G2-1.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FivePointEnergy.Tasks.G2.Task_G2_4

open FivePointEnergy.TaskStatements.G2 (Coord coordDirection mixedPartial DerivativeTerm evalTerms
  deriveTerms)

/-! ### Coordinates along a coordinate direction -/

/-- The coordinates of the `i`-th coordinate direction. -/
theorem coordDirection_apply {n : ℕ} (i j : Fin n) :
    coordDirection i j = if j = i then (1 : ℝ) else 0 := by
  rw [coordDirection, PiLp.toLp_apply, Pi.single_apply]

/-- Moving `q` along the `i`-th coordinate direction only changes the `i`-th coordinate. -/
theorem add_smul_coordDirection_apply {n : ℕ} (q : Coord n) (h : ℝ) (i j : Fin n) :
    (q + h • coordDirection i) j = if j = i then q j + h else q j := by
  rw [PiLp.add_apply, PiLp.smul_apply, coordDirection_apply, smul_eq_mul]
  by_cases hj : j = i
  · simp [hj]
  · simp [hj]

/-- The line `h ↦ q + h • v` has derivative `v` at `0`. -/
theorem hasDerivAt_line {n : ℕ} (q v : Coord n) : HasDerivAt (fun h : ℝ => q + h • v) v 0 := by
  refine (hasDerivAt_const (0 : ℝ) q).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
    |>.congr_deriv ?_
  simp

/-- A differentiable function is differentiable along every line. -/
theorem differentiableAt_comp_line {n : ℕ} {F : Coord n → ℝ} (hF : Differentiable ℝ F) (q v : Coord n) :
    DifferentiableAt ℝ (fun h : ℝ => F (q + h • v)) 0 :=
  (hF (q + (0 : ℝ) • v)).comp (0 : ℝ) (hasDerivAt_line q v).differentiableAt

/-- A differentiable function's Fréchet derivative in a direction is a one-variable derivative. -/
theorem fderiv_eq_deriv {n : ℕ} {F : Coord n → ℝ} {q : Coord n} (hF : DifferentiableAt ℝ F q)
    (v : Coord n) : fderiv ℝ F q v = deriv (fun h : ℝ => F (q + h • v)) 0 := by
  have h0 : q + (0 : ℝ) • v = q := by simp
  have h1 : HasFDerivAt F (fderiv ℝ F q) (q + (0 : ℝ) • v) := by
    rw [h0]
    exact hF.hasFDerivAt
  exact (h1.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line q v)).deriv.symm

/-- The quadratic `B + h • (2A + h)` has derivative `2A` at `0`. -/
theorem hasDerivAt_move (B A : ℝ) : HasDerivAt (fun h : ℝ => B + h * (2 * A + h)) (2 * A) 0 := by
  refine (hasDerivAt_const (0 : ℝ) B).fun_add
    ((hasDerivAt_id (0 : ℝ)).fun_mul
      ((hasDerivAt_const (0 : ℝ) (2 * A)).fun_add (hasDerivAt_id (0 : ℝ))))
    |>.congr_deriv ?_
  simp

/-! ### The monomials of a term -/

/-- The product of monomials, with the `i`-th factor pulled out. -/
theorem prod_erase (f : Fin 4 → ℝ) (i : Fin 4) :
    (∏ j : Fin 4, f j) = f i * ∏ j ∈ Finset.univ.erase i, f j := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]

/-- The monomials of the point moved along the `i`-th direction. -/
theorem prod_shift (T : DerivativeTerm) (q : Coord 4) (i : Fin 4) (h : ℝ) :
    (∏ j : Fin 4, (q + h • coordDirection i) j ^ T.exp j) =
      (q i + h) ^ T.exp i * ∏ j ∈ Finset.univ.erase i, q j ^ T.exp j := by
  rw [prod_erase]
  refine congrArg₂ (fun x y : ℝ => x * y) ?_ ?_
  · rw [add_smul_coordDirection_apply, ite_eq_left rfl]
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [add_smul_coordDirection_apply, ite_eq_right (Finset.ne_of_mem_erase hj)]

/-- The monomials after the exponent at `i` has been replaced. -/
theorem prod_update (T : DerivativeTerm) (q : Coord 4) (i : Fin 4) (k : ℕ) :
    (∏ j : Fin 4, q j ^ Function.update T.exp i k j) =
      q i ^ k * ∏ j ∈ Finset.univ.erase i, q j ^ T.exp j := by
  rw [prod_erase]
  refine congrArg₂ (fun x y : ℝ => x * y) ?_ ?_
  · rw [Function.update_self]
  · exact Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The first denominator along the `i`-th direction when `i` is one of the first two coordinates. -/
theorem denom_left_move (q : Coord 4) (h : ℝ) {i : Fin 4} (hi : i.val < 2) :
    1 + (q + h • coordDirection i) 0 ^ 2 + (q + h • coordDirection i) 1 ^ 2 =
      (1 + q 0 ^ 2 + q 1 ^ 2) + h * (2 * q i + h) := by
  rw [add_smul_coordDirection_apply, add_smul_coordDirection_apply]
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl <;> simp <;> ring

/-- The first denominator along the `i`-th direction when `i` is one of the last two coordinates. -/
theorem denom_left_const (q : Coord 4) (h : ℝ) {i : Fin 4} (hi : ¬ i.val < 2) :
    1 + (q + h • coordDirection i) 0 ^ 2 + (q + h • coordDirection i) 1 ^ 2 = 1 + q 0 ^ 2 + q 1 ^ 2 := by
  rw [add_smul_coordDirection_apply, add_smul_coordDirection_apply]
  have : i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl <;> simp

/-- The second denominator along the `i`-th direction when `i` is one of the first two coordinates. -/
theorem denom_right_const (q : Coord 4) (h : ℝ) {i : Fin 4} (hi : i.val < 2) :
    1 + (q + h • coordDirection i) 2 ^ 2 + (q + h • coordDirection i) 3 ^ 2 = 1 + q 2 ^ 2 + q 3 ^ 2 := by
  rw [add_smul_coordDirection_apply, add_smul_coordDirection_apply]
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl <;> simp

/-- The second denominator along the `i`-th direction when `i` is one of the last two coordinates. -/
theorem denom_right_move (q : Coord 4) (h : ℝ) {i : Fin 4} (hi : ¬ i.val < 2) :
    1 + (q + h • coordDirection i) 2 ^ 2 + (q + h • coordDirection i) 3 ^ 2 =
      (1 + q 2 ^ 2 + q 3 ^ 2) + h * (2 * q i + h) := by
  rw [add_smul_coordDirection_apply, add_smul_coordDirection_apply]
  have : i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl <;> simp <;> ring

/-- Evaluation along the first-point coordinate directions, in quotient form. -/
theorem eval_shift_left (T : DerivativeTerm) (q : Coord 4) (i : Fin 4) (h : ℝ) (hi : i.val < 2) :
    T.eval (q + h • coordDirection i) =
      (T.coeff : ℝ) *
        ((q i + h) ^ T.exp i * ∏ j ∈ Finset.univ.erase i, q j ^ T.exp j) /
        (((1 + q 0 ^ 2 + q 1 ^ 2) + h * (2 * q i + h)) ^ T.leftPower *
          (1 + q 2 ^ 2 + q 3 ^ 2) ^ T.rightPower) := by
  rw [DerivativeTerm.eval, prod_shift, denom_left_move q h hi, denom_right_const q h hi]

/-- Evaluation along the second-point coordinate directions, in quotient form. -/
theorem eval_shift_right (T : DerivativeTerm) (q : Coord 4) (i : Fin 4) (h : ℝ) (hi : ¬ i.val < 2) :
    T.eval (q + h • coordDirection i) =
      (T.coeff : ℝ) *
        ((q i + h) ^ T.exp i * ∏ j ∈ Finset.univ.erase i, q j ^ T.exp j) /
        (((1 + q 2 ^ 2 + q 3 ^ 2) + h * (2 * q i + h)) ^ T.rightPower *
          (1 + q 0 ^ 2 + q 1 ^ 2) ^ T.leftPower) := by
  rw [DerivativeTerm.eval, prod_shift, denom_left_const q h hi, denom_right_move q h hi,
    mul_comm ((1 + q 0 ^ 2 + q 1 ^ 2) ^ T.leftPower)
      ((1 + q 2 ^ 2 + q 3 ^ 2 + h * (2 * q i + h)) ^ T.rightPower)]

/-! ### One quotient-rule step -/

/-- The quotient rule for `c • (A + h) ^ n • C / ((B + h • (2A + h)) ^ u • G)` at `h = 0`:
the differentiated numerator over the old denominators, plus `-2u` times the numerator with
one more factor `A` over the denominators with the moving power increased by one. -/
theorem hasDerivAt_quot_step (c C A B G : ℝ) (n u : ℕ) (hB : B ≠ 0) (hG : G ≠ 0) :
    HasDerivAt (fun h : ℝ => c * ((A + h) ^ n * C) / ((B + h * (2 * A + h)) ^ u * G))
      ((c * (n : ℝ)) * (A ^ (n - 1) * C) / (B ^ u * G) +
        (-2 * (u : ℝ) * c) * (A ^ (n + 1) * C) / (B ^ (u + 1) * G)) 0 := by
  have h1 : HasDerivAt (fun h : ℝ => A + h) 1 0 := by
    refine (hasDerivAt_const (0 : ℝ) A).fun_add (hasDerivAt_id (0 : ℝ)) |>.congr_deriv ?_
    simp
  have h4 := (h1.fun_pow n).mul_const C |>.const_mul c
  have h6 := (hasDerivAt_move B A).fun_pow u |>.mul_const G
  have hB0 : B + 0 * (2 * A + 0) ≠ 0 := by simpa using hB
  refine (h4.fun_div h6 (mul_ne_zero (pow_ne_zero u hB0) hG)).congr_deriv ?_
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simp only [pow_zero, Nat.cast_zero, zero_mul, mul_zero, sub_zero, Nat.zero_add, mul_one,
      add_zero]
    field_simp
    ring
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hu.ne'
    simp only [add_zero, mul_one, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    rw [pow_succ' B (u + 1), pow_succ' B u, pow_succ' A n]
    have hBu : B ^ u ≠ 0 := pow_ne_zero u hB
    field_simp
    ring

/-- The derivative along a coordinate direction is the list sum of the step terms. -/
theorem hasDerivAt_step (T : DerivativeTerm) (i : Fin 4) (q : Coord 4) :
    HasDerivAt (fun h : ℝ => T.eval (q + h • coordDirection i))
      (((T.step i).map (fun U => U.eval q)).sum) 0 := by
  simp only [DerivativeTerm.step, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hD0 : (1 + q 0 ^ 2 + q 1 ^ 2 : ℝ) ≠ 0 := by positivity
  have hE0 : (1 + q 2 ^ 2 + q 3 ^ 2 : ℝ) ≠ 0 := by positivity
  by_cases hi : i.val < 2
  · simp only [fun h => eval_shift_left T q i h hi]
    refine (hasDerivAt_quot_step ((T.coeff : ℝ)) _ (q i) (1 + q 0 ^ 2 + q 1 ^ 2) _ (T.exp i)
      T.leftPower hD0 (pow_ne_zero _ hE0)).congr_deriv ?_
    simp only [DerivativeTerm.eval, prod_update, ite_eq_left hi, Int.cast_mul, Int.cast_neg,
      Int.cast_natCast, Int.cast_ofNat]
    ring
  · simp only [fun h => eval_shift_right T q i h hi]
    refine (hasDerivAt_quot_step ((T.coeff : ℝ)) _ (q i) (1 + q 2 ^ 2 + q 3 ^ 2) _ (T.exp i)
      T.rightPower hE0 (pow_ne_zero _ hD0)).congr_deriv ?_
    simp only [DerivativeTerm.eval, prod_update, ite_eq_right hi, Int.cast_mul, Int.cast_neg,
      Int.cast_natCast, Int.cast_ofNat]
    ring

theorem stepCorrect (T : DerivativeTerm) (i : Fin 4) (q : Coord 4) :
    deriv (fun h : ℝ => T.eval (q + h • coordDirection i)) 0 =
      ((T.step i).map (fun U => U.eval q)).sum :=
  (hasDerivAt_step T i q).deriv

/-! ### Degree constraints are preserved -/

theorem stepDegree (T : DerivativeTerm) (i : Fin 4) (h : T.degreeOK) :
    ∀ U ∈ T.step i, U.coeff = 0 ∨ U.degreeOK := by
  obtain ⟨h1, h2⟩ := h
  intro U hU
  simp only [DerivativeTerm.step, List.mem_cons, List.not_mem_nil, or_false] at hU
  rcases hU with rfl | rfl
  · by_cases hz : T.exp i = 0
    · exact Or.inl (by rw [hz]; simp)
    · refine Or.inr ⟨?_, ?_⟩ <;>
      · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> simp [Function.update] <;> omega
  · refine Or.inr ⟨?_, ?_⟩ <;>
    · by_cases hi : i.val < 2
      · have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl <;> simp [Function.update] <;> omega
      · have : i = 2 ∨ i = 3 := by omega
        rcases this with rfl | rfl <;> simp [Function.update] <;> omega

/-! ### The universal monomial bound -/

/-- `r ^ k ≤ (1 + r) ^ n` for `r ≥ 0` and `k ≤ n`. -/
theorem pow_le_pow_one_add {r : ℝ} (hr : 0 ≤ r) {k n : ℕ} (hk : k ≤ n) : r ^ k ≤ (1 + r) ^ n :=
  (pow_le_pow_left₀ hr (by linarith) k).trans (pow_le_pow_right₀ (by linarith) hk)

/-- The two-variable monomial bound for `α ≤ β`: `|a ^ α b ^ β| • 2 ^ α ≤ (1 + a ^ 2 + b ^ 2) ^ u`. -/
theorem pair_bound_of_le {a b : ℝ} {α β u : ℕ} (hαβ : α ≤ β) (h : α + β ≤ 2 * u) :
    |a ^ α * b ^ β| * 2 ^ α ≤ (1 + a ^ 2 + b ^ 2) ^ u := by
  have hA : 0 ≤ a ^ 2 := sq_nonneg a
  have hB : 0 ≤ b ^ 2 := sq_nonneg b
  have hβ : 2 * β = 2 * α + 2 * (β - α) := by omega
  have hsquare : (a ^ α * b ^ β) ^ 2 = (a ^ 2 * b ^ 2) ^ α * (b ^ 2) ^ (β - α) := by
    have e1 : (a ^ α * b ^ β) ^ 2 = a ^ (2 * α) * b ^ (2 * β) := by
      rw [mul_pow, ← pow_mul a α 2, ← pow_mul b β 2, mul_comm α 2, mul_comm β 2]
    have e2 : b ^ (2 * β) = b ^ (2 * α) * b ^ (2 * (β - α)) := by rw [hβ, pow_add]
    have e3 : a ^ (2 * α) * b ^ (2 * α) * b ^ (2 * (β - α)) =
        (a ^ 2 * b ^ 2) ^ α * (b ^ 2) ^ (β - α) := by
      rw [pow_mul a 2 α, pow_mul b 2 α, pow_mul b 2 (β - α), ← mul_pow]
    rw [e1, e2, ← mul_assoc, e3]
  have h4 : 4 * (a ^ 2 * b ^ 2) ≤ (a ^ 2 + b ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  have h24 : ((2 : ℝ) ^ α) ^ 2 = 4 ^ α := by rw [pow_two, ← mul_pow]; norm_num
  have hfinal : ((a ^ α * b ^ β) ^ 2) * (2 ^ α) ^ 2 ≤ ((1 + a ^ 2 + b ^ 2) ^ u) ^ 2 := by
    calc ((a ^ α * b ^ β) ^ 2) * (2 ^ α) ^ 2
        = (4 * (a ^ 2 * b ^ 2)) ^ α * (b ^ 2) ^ (β - α) := by
          rw [hsquare, h24, mul_pow 4 (a ^ 2 * b ^ 2) α]
          ring
      _ ≤ ((a ^ 2 + b ^ 2) ^ 2) ^ α * (b ^ 2) ^ (β - α) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h4 α) (by positivity)
      _ ≤ ((a ^ 2 + b ^ 2) ^ 2) ^ α * (a ^ 2 + b ^ 2) ^ (β - α) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB (by linarith) _) (by positivity)
      _ = (a ^ 2 + b ^ 2) ^ (α + β) := by
        rw [← pow_mul (a ^ 2 + b ^ 2) 2 α, ← pow_add, show 2 * α + (β - α) = α + β from by omega]
      _ ≤ (1 + (a ^ 2 + b ^ 2)) ^ (2 * u) := pow_le_pow_one_add (by positivity) h
      _ = ((1 + a ^ 2 + b ^ 2) ^ u) ^ 2 := by rw [mul_comm 2 u, pow_mul]; congr 1; ring
  have hsq : (|a ^ α * b ^ β| * 2 ^ α) ^ 2 = (a ^ α * b ^ β) ^ 2 * (2 ^ α) ^ 2 := by
    rw [mul_pow, sq_abs]
  refine (sq_le_sq₀ (mul_nonneg (abs_nonneg _) (pow_nonneg (by norm_num) α))
    (pow_nonneg (by positivity) _)).mp ?_
  rw [hsq]
  exact hfinal

/-- The two-variable monomial bound in terms of `min α β`. -/
theorem pair_bound {a b : ℝ} {α β u : ℕ} (h : α + β ≤ 2 * u) :
    |a ^ α * b ^ β| * 2 ^ min α β ≤ (1 + a ^ 2 + b ^ 2) ^ u := by
  rcases le_total α β with hαβ | hβα
  · rw [min_eq_left hαβ]
    exact pair_bound_of_le hαβ h
  · rw [min_eq_right hβα]
    calc |a ^ α * b ^ β| * 2 ^ β = |b ^ β * a ^ α| * 2 ^ β := by rw [abs_mul, abs_mul]; ring
      _ ≤ (1 + b ^ 2 + a ^ 2) ^ u := pair_bound_of_le hβα (by omega)
      _ = (1 + a ^ 2 + b ^ 2) ^ u := by ring

theorem termBound (T : DerivativeTerm) (q : Coord 4) (h : T.degreeOK) : |T.eval q| ≤ T.bound := by
  have h1 := pair_bound (a := q 0) (b := q 1) (α := T.exp 0) (β := T.exp 1) (u := T.leftPower) h.1
  have h2 := pair_bound (a := q 2) (b := q 3) (α := T.exp 2) (β := T.exp 3) (u := T.rightPower) h.2
  have hD : 0 < (1 + q 0 ^ 2 + q 1 ^ 2) ^ T.leftPower := by positivity
  have hE : 0 < (1 + q 2 ^ 2 + q 3 ^ 2) ^ T.rightPower := by positivity
  have hprod : |q 0 ^ T.exp 0 * q 1 ^ T.exp 1 * q 2 ^ T.exp 2 * q 3 ^ T.exp 3| =
      |q 0 ^ T.exp 0 * q 1 ^ T.exp 1| * |q 2 ^ T.exp 2 * q 3 ^ T.exp 3| := by
    rw [show q 0 ^ T.exp 0 * q 1 ^ T.exp 1 * q 2 ^ T.exp 2 * q 3 ^ T.exp 3 =
      (q 0 ^ T.exp 0 * q 1 ^ T.exp 1) * (q 2 ^ T.exp 2 * q 3 ^ T.exp 3) from by ring, abs_mul]
  have hmul : (|q 0 ^ T.exp 0 * q 1 ^ T.exp 1| * 2 ^ min (T.exp 0) (T.exp 1)) *
      (|q 2 ^ T.exp 2 * q 3 ^ T.exp 3| * 2 ^ min (T.exp 2) (T.exp 3)) ≤
      (1 + q 0 ^ 2 + q 1 ^ 2) ^ T.leftPower * (1 + q 2 ^ 2 + q 3 ^ 2) ^ T.rightPower :=
    mul_le_mul h1 h2 (mul_nonneg (abs_nonneg _) (pow_nonneg (by norm_num) _)) hD.le
  have hmul' : |(T.coeff : ℝ)| * ((|q 0 ^ T.exp 0 * q 1 ^ T.exp 1| * 2 ^ min (T.exp 0) (T.exp 1)) *
      (|q 2 ^ T.exp 2 * q 3 ^ T.exp 3| * 2 ^ min (T.exp 2) (T.exp 3))) ≤
      |(T.coeff : ℝ)| * ((1 + q 0 ^ 2 + q 1 ^ 2) ^ T.leftPower * (1 + q 2 ^ 2 + q 3 ^ 2) ^ T.rightPower) :=
    mul_le_mul_of_nonneg_left hmul (abs_nonneg _)
  rw [DerivativeTerm.bound, pow_add, DerivativeTerm.eval, Fin.prod_univ_four, abs_div,
    abs_mul ((T.coeff : ℝ)) _, hprod,
    abs_mul ((1 + q 0 ^ 2 + q 1 ^ 2) ^ T.leftPower) ((1 + q 2 ^ 2 + q 3 ^ 2) ^ T.rightPower),
    abs_of_pos hD, abs_of_pos hE, div_le_div_iff₀ (mul_pos hD hE) (by positivity)]
  -- the remaining inequality is `hmul'` up to the order of the factors
  convert hmul' using 1
  ring

/-! ### Iterated derivatives -/

theorem contDiff_coord (j : Fin 4) : ContDiff ℝ ⊤ (fun q : Coord 4 => q j) := by
  have := (EuclideanSpace.proj j : Coord 4 →L[ℝ] ℝ).contDiff (n := ⊤)
  simpa [EuclideanSpace.coe_proj] using this

theorem contDiff_eval (T : DerivativeTerm) : ContDiff ℝ ⊤ (T.eval) := by
  have hD : ContDiff ℝ ⊤ (fun q : Coord 4 => 1 + q 0 ^ 2 + q 1 ^ 2) :=
    contDiff_const.add ((contDiff_coord 0).pow 2) |>.add ((contDiff_coord 1).pow 2)
  have hE : ContDiff ℝ ⊤ (fun q : Coord 4 => 1 + q 2 ^ 2 + q 3 ^ 2) :=
    contDiff_const.add ((contDiff_coord 2).pow 2) |>.add ((contDiff_coord 3).pow 2)
  have hnum : ContDiff ℝ ⊤ (fun q : Coord 4 => (T.coeff : ℝ) * ∏ i : Fin 4, q i ^ T.exp i) :=
    contDiff_const.mul (contDiff_prod fun j _ => (contDiff_coord j).pow (T.exp j))
  exact hnum.div (hD.pow T.leftPower |>.mul (hE.pow T.rightPower)) (fun q => by positivity)

theorem contDiff_evalTerms (terms : List DerivativeTerm) : ContDiff ℝ ⊤ (evalTerms terms) := by
  induction terms with
  | nil => exact contDiff_const
  | cons T terms ih =>
    show ContDiff ℝ ⊤ fun q => T.eval q + evalTerms terms q
    exact (contDiff_eval T).add ih

theorem differentiable_evalTerms (terms : List DerivativeTerm) : Differentiable ℝ (evalTerms terms) :=
  (contDiff_evalTerms terms).differentiable (by simp)

/-- One step for a list: the derivative of the sum is the sum of the step terms. -/
theorem deriv_evalTerms (terms : List DerivativeTerm) (i : Fin 4) (q : Coord 4) :
    deriv (fun h : ℝ => evalTerms terms (q + h • coordDirection i)) 0 =
      evalTerms (terms.flatMap (fun T => T.step i)) q := by
  induction terms generalizing q with
  | nil => simp [evalTerms]
  | cons T terms ih =>
    have hdiff : DifferentiableAt ℝ (fun h : ℝ => T.eval (q + h • coordDirection i)) 0 :=
      (hasDerivAt_step T i q).differentiableAt
    have hdiff' : DifferentiableAt ℝ (fun h : ℝ => evalTerms terms (q + h • coordDirection i)) 0 :=
      differentiableAt_comp_line (differentiable_evalTerms terms) q (coordDirection i)
    exact (deriv_add hdiff hdiff').trans (by
      rw [stepCorrect, ih]
      simp [evalTerms, List.flatMap_cons, List.map_append, List.sum_append])

/-- The Fréchet derivative of a list along a coordinate direction. -/
theorem fderiv_evalTerms (terms : List DerivativeTerm) (i : Fin 4) (q : Coord 4) :
    fderiv ℝ (evalTerms terms) q (coordDirection i) =
      evalTerms (terms.flatMap (fun T => T.step i)) q := by
  rw [fderiv_eq_deriv ((differentiable_evalTerms terms) q) _, deriv_evalTerms]

/-- For a smooth function, the first direction of a word is differentiated first. Mathlib's
`iteratedFDeriv` differentiates in the first direction last (`iteratedFDeriv_succ_apply_left`), so
this is the symmetry of mixed partials, obtained by induction from the second-order case. -/
theorem iteratedFDeriv_succ_apply_cons {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∀ (n : ℕ) (f : E → F), ContDiff ℝ ⊤ f → ∀ (x a : E) (v : Fin n → E),
      (iteratedFDeriv ℝ (n + 1) f x) (Fin.cons a v) =
        (iteratedFDeriv ℝ n (fun y => fderiv ℝ f y a) x) v := by
  intro n
  induction n with
  | zero => intro f hf x a v; simp
  | succ n ih =>
    intro f hf x a v
    have hdiff : ∀ (k : ℕ) (y : E), DifferentiableAt ℝ (iteratedFDeriv ℝ k f) y := fun k y =>
      Differentiable.differentiableAt (x := y) (hf.differentiable_iteratedFDeriv (m := k) (by simp))
    have hsm : ContDiff ℝ ⊤ (fun y => fderiv ℝ f y a) :=
      (hf.fderiv_right le_top).clm_apply contDiff_const
    have hsm' : ContDiff ℝ ⊤ (fun y => fderiv ℝ f y (v 0)) :=
      (hf.fderiv_right le_top).clm_apply contDiff_const
    -- moving a constant into the argument of a Fréchet derivative
    have hkey : ∀ (u w : E) (y : E),
        fderiv ℝ (fun z => fderiv ℝ f z u) y w = fderiv ℝ (fderiv ℝ f) y w u := by
      intro u w y
      have hc : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y :=
        ((hf.fderiv_right (m := ⊤) le_top).differentiable (by simp) y).hasFDerivAt
      have h' := congrArg (fun L : E →L[ℝ] F => L w) (hc.clm_apply (hasFDerivAt_const u y)).fderiv
      simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero,
        zero_add, ContinuousLinearMap.flip_apply] at h'
      exact h'
    -- the second-order symmetry of the mixed partials
    have hsym : ∀ y : E,
        fderiv ℝ (fun z => fderiv ℝ f z a) y (v 0) = fderiv ℝ (fun z => fderiv ℝ f z (v 0)) y a := by
      intro y
      rw [hkey a (v 0) y, hkey (v 0) a y]
      exact (hf.contDiffAt (x := y)).isSymmSndFDerivAt (n := ⊤) (by simp) |>.eq (v 0) a
    have h1 : (iteratedFDeriv ℝ (n + 2) f x) (Fin.cons a v) =
        fderiv ℝ (fun y => (iteratedFDeriv ℝ (n + 1) f y) v) x a := by
      rw [DifferentiableAt.iteratedFDeriv_succ_apply_left' (hdiff (n + 1) x)]
      simp only [Fin.tail_cons, Fin.cons_zero]
    have h2 : (fun y => (iteratedFDeriv ℝ (n + 1) f y) v) =
        (fun y => (iteratedFDeriv ℝ n (fun z => fderiv ℝ f z (v 0)) y) (Fin.tail v)) := by
      funext y
      calc (iteratedFDeriv ℝ (n + 1) f y) v
          = (iteratedFDeriv ℝ (n + 1) f y) (Fin.cons (v 0) (Fin.tail v)) := by rw [Fin.cons_self_tail]
        _ = _ := ih f hf y (v 0) (Fin.tail v)
    have h5 : (iteratedFDeriv ℝ (n + 1) (fun z => fderiv ℝ f z (v 0)) x) (Fin.cons a (Fin.tail v)) =
        fderiv ℝ (fun y => (iteratedFDeriv ℝ n (fun z => fderiv ℝ f z (v 0)) y) (Fin.tail v)) x a := by
      rw [DifferentiableAt.iteratedFDeriv_succ_apply_left'
        (Differentiable.differentiableAt (x := x)
          (hsm'.differentiable_iteratedFDeriv (m := n) (by simp)))]
      simp only [Fin.tail_cons, Fin.cons_zero]
    rw [h1, h2, ← h5, ih _ hsm' x a (Fin.tail v), ← funext hsym]
    calc (iteratedFDeriv ℝ n (fun y => fderiv ℝ (fun z => fderiv ℝ f z a) y (v 0)) x) (Fin.tail v)
        = (iteratedFDeriv ℝ (n + 1) (fun y => fderiv ℝ f y a) x) (Fin.cons (v 0) (Fin.tail v)) :=
          (ih _ hsm x (v 0) (Fin.tail v)).symm
      _ = _ := by rw [Fin.cons_self_tail]

theorem iteratedCorrect (m : ℕ) (I : Fin m → Fin 4) (terms : List DerivativeTerm) (q : Coord 4) :
    mixedPartial I (evalTerms terms) q = evalTerms (deriveTerms (List.ofFn I) terms) q := by
  unfold mixedPartial
  induction m generalizing terms q with
  | zero => simp [deriveTerms, List.ofFn_zero]
  | succ n ih =>
    rw [show (fun j : Fin (n + 1) => coordDirection (I j)) =
      Fin.cons (coordDirection (I 0)) (fun j : Fin n => coordDirection (I j.succ)) from by
        funext j; cases j using Fin.cases <;> simp]
    rw [iteratedFDeriv_succ_apply_cons n (evalTerms terms) (contDiff_evalTerms terms) q _ _,
      funext (fderiv_evalTerms terms (I 0)),
      show (fun j : Fin n => coordDirection (I j.succ)) = fun j => coordDirection ((I ∘ Fin.succ) j) from
        rfl,
      ih (I ∘ Fin.succ) _ q, List.ofFn_succ]
    simp only [deriveTerms, List.foldl_cons, Function.comp_def]

/-! ### The task -/

theorem proof : FivePointEnergy.TaskStatements.G2.G2_4 :=
  ⟨stepCorrect, stepDegree, termBound, iteratedCorrect⟩

end FivePointEnergy.Tasks.G2.Task_G2_4

-- Local axiom audit (the project's `verify_task.py` repeats this on the delivered module).
#print axioms FivePointEnergy.Tasks.G2.Task_G2_4.proof
