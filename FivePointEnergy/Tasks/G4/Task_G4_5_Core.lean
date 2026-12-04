module

public import FivePointEnergy.TaskStatements.G4
public import FivePointEnergy.Tasks.G4.Task_G4_1
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G4-5: the parameter derivative on the closed critical rectangle (Schwartz v4 §7.3)

Core lemmas for the delivery `FivePointEnergy.Tasks.G4.Task_G4_5.proof`. The certificate itself
lives in `Task_G4_5_Data.lean`; this file proves everything that does not depend on the numbers.

## Method

`difference s t` is a six-term sum `Σ_k c_k q_k(t) ^ (s / 2)`, so its `s`-derivative is
`½ Σ_k c_k q_k ^ (s / 2) log q_k`. Each term is bounded on a grid cell by the two enclosures
`q_k ^ (s / 2) ∈ [L, U]` and `log q_k ∈ [ℓ, h]` coming from C-2's rectangle checkers:

* for `c_k > 0`, `c_k q_k ^ u log q_k ≤ c_k L h` (lower bound of the power times the upper bound of
  the logarithm, both nonpositive in the product);
* for `c_k < 0`, `c_k q_k ^ u log q_k ≤ c_k U ℓ` (upper bound of the power times the lower bound of
  the logarithm).

The base ranges over a `t`-cell come from the monotonicity of `oppositeBase` and `poleBase` on `I`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FivePointEnergy.Tasks.G4.Task_G4_5

open FivePointEnergy FivePointEnergy.Contracts FivePointEnergy.TaskStatements.G4
open FivePointEnergy.Tasks.G4.Task_G4_1

/-! ### The six bases and their coefficients -/

/-- The six bases of the diagonal difference, in the order used by the certificate. -/
def base (k : Fin 6) (t : ℝ) : ℝ :=
  match k.val with
  | 0 => oppositeBase t
  | 1 => poleBase t
  | 2 => 2 * oppositeBase t
  | 3 => 1 / 2
  | 4 => 1 / 3
  | _ => 1 / 4

/-- The coefficients of the six bases in `difference`. -/
def coeff (k : Fin 6) : ℝ :=
  match k.val with
  | 0 => 2
  | 1 => 4
  | 2 => 4
  | 3 => -6
  | 4 => -3
  | _ => -1

theorem base_pos (k : Fin 6) {t : ℝ} (ht : 0 < t) : 0 < base k t := by
  fin_cases k
  · exact oppositeBase_pos ht
  · exact poleBase_pos t
  · have h := oppositeBase_pos ht
    simp only [base]
    linarith
  · simp only [base]
    norm_num
  · simp only [base]
    norm_num
  · simp only [base]
    norm_num

/-! ### The derivative of the diagonal difference -/

/-- For a fixed positive base, `q ^ (u / 2)` has derivative `q ^ (s / 2) · ½ log q` at `u = s`. -/
theorem hasDerivAt_rpow_half {q s : ℝ} (hq : 0 < q) :
    HasDerivAt (fun u : ℝ => q ^ (u / 2)) (q ^ (s / 2) * ((1 / 2 : ℝ) * Real.log q)) s := by
  have h : HasStrictDerivAt (fun u : ℝ => (q ^ (1 / 2 : ℝ)) ^ u)
      ((q ^ (1 / 2 : ℝ)) ^ s * Real.log (q ^ (1 / 2 : ℝ))) s :=
    Real.hasStrictDerivAt_const_rpow (Real.rpow_pos_of_pos hq _) s
  have hfun : (fun u : ℝ => (q ^ (1 / 2 : ℝ)) ^ u) = (fun u : ℝ => q ^ (u / 2)) := by
    ext u
    rw [← Real.rpow_mul hq.le]
    congr 1
    ring
  rw [hfun] at h
  refine h.hasDerivAt.congr_deriv ?_
  rw [Real.log_rpow hq]
  have hpow : (q ^ (1 / 2 : ℝ)) ^ s = q ^ (s / 2) := by
    rw [← Real.rpow_mul hq.le]
    congr 1
    ring
  rw [hpow]

/-- The diagonal difference as the six-term sum over the bases. -/
theorem difference_eq_base (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    difference s t = ∑ k : Fin 6, coeff k * base k t ^ (s / 2) := by
  rw [difference_formula s t hs ht, Fin.sum_univ_six]
  simp [coeff, base, crossBase_self t]
  ring

/-- The `s`-derivative of the diagonal difference at a positive parameter. -/
theorem deriv_difference {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    deriv (fun u => difference u t) s =
      (1 / 2 : ℝ) * ∑ k : Fin 6, coeff k * base k t ^ (s / 2) * Real.log (base k t) := by
  have hterm (k : Fin 6) :
      HasDerivAt (fun u : ℝ => coeff k * base k t ^ (u / 2))
        (coeff k * (base k t ^ (s / 2) * ((1 / 2 : ℝ) * Real.log (base k t)))) s :=
    (hasDerivAt_rpow_half (base_pos k ht)).const_mul (coeff k)
  have hsum : HasDerivAt (fun u : ℝ => ∑ k : Fin 6, coeff k * base k t ^ (u / 2))
      (∑ k : Fin 6, coeff k * (base k t ^ (s / 2) * ((1 / 2 : ℝ) * Real.log (base k t)))) s := by
    exact HasDerivAt.fun_sum fun k _ => hterm k
  have heq : (fun u : ℝ => difference u t) =ᶠ[nhds s]
      (fun u : ℝ => ∑ k : Fin 6, coeff k * base k t ^ (u / 2)) := by
    filter_upwards [Ioi_mem_nhds hs] with u hu
    exact difference_eq_base u t hu ht
  have hderiv : HasDerivAt (fun u : ℝ => difference u t)
      (∑ k : Fin 6, coeff k * (base k t ^ (s / 2) * ((1 / 2 : ℝ) * Real.log (base k t)))) s :=
    hsum.congr_of_eventuallyEq heq
  rw [hderiv.deriv]
  simp [Fin.sum_univ_six, coeff, base]
  ring

/-! ### Monotonicity of the two bases on the critical interval -/

/-- `oppositeBase` is decreasing on `(0, 1]`. -/
theorem oppositeBase_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    oppositeBase y ≤ oppositeBase x := by
  have hy0 : 0 < y := lt_of_lt_of_le hx hxy
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
  have hy2 : 0 < y ^ 2 := sq_pos_of_pos hy0
  have hkey : oppositeBase x - oppositeBase y =
      (y ^ 2 - x ^ 2) * (1 - x ^ 2 * y ^ 2) / (16 * x ^ 2 * y ^ 2) := by
    unfold oppositeBase
    field_simp [ne_of_gt hx2, ne_of_gt hy2]
    ring
  have hxy2 : 0 ≤ y ^ 2 - x ^ 2 := by
    have h : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (le_of_lt hx) hxy 2
    linarith
  have hx1 : x ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (le_of_lt hx) (le_trans hxy hy) 2
  have hy1 : y ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (le_of_lt hy0) hy 2
  have h1 : 0 ≤ 1 - x ^ 2 * y ^ 2 := by
    have hprod : x ^ 2 * y ^ 2 ≤ 1 := by
      calc x ^ 2 * y ^ 2 ≤ 1 * y ^ 2 := mul_le_mul_of_nonneg_right hx1 (sq_nonneg y)
        _ = y ^ 2 := one_mul _
        _ ≤ 1 := hy1
    linarith
  have hnum : 0 ≤ (y ^ 2 - x ^ 2) * (1 - x ^ 2 * y ^ 2) := mul_nonneg hxy2 h1
  have hden : 0 < 16 * x ^ 2 * y ^ 2 := by positivity
  have hdiff : 0 ≤ oppositeBase x - oppositeBase y := by
    rw [hkey]
    exact div_nonneg hnum hden.le
  linarith

/-- `poleBase` is increasing. -/
theorem poleBase_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : poleBase x ≤ poleBase y := by
  unfold poleBase
  have h : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (le_of_lt hx) hxy 2
  linarith

/-! ### The base ranges over a `t`-cell -/

/-- The `t`-cell endpoints `t_j = (440 + j) / 512`. -/
def tLoR (j : Fin 8) : ℝ := (440 + (j : ℝ)) / 512

/-- The upper `t`-cell endpoint `t_{j+1} = (441 + j) / 512`. -/
def tHiR (j : Fin 8) : ℝ := (441 + (j : ℝ)) / 512

/-- The exact range of the `k`-th base over the `j`-th `t`-cell, as a real number. -/
def qLoR (j : Fin 8) (k : Fin 6) : ℝ :=
  match k.val with
  | 0 => oppositeBase (tHiR j)
  | 1 => poleBase (tLoR j)
  | 2 => 2 * oppositeBase (tHiR j)
  | 3 => 1 / 2
  | 4 => 1 / 3
  | _ => 1 / 4

/-- The upper end of that range. -/
def qHiR (j : Fin 8) (k : Fin 6) : ℝ :=
  match k.val with
  | 0 => oppositeBase (tLoR j)
  | 1 => poleBase (tHiR j)
  | 2 => 2 * oppositeBase (tLoR j)
  | 3 => 1 / 2
  | 4 => 1 / 3
  | _ => 1 / 4

theorem tLoR_pos (j : Fin 8) : 0 < tLoR j := by
  unfold tLoR
  positivity

theorem tHiR_le_one (j : Fin 8) : tHiR j ≤ 1 := by
  have hj : (j : ℝ) ≤ 7 := by exact_mod_cast Nat.le_pred_of_lt (Fin.is_lt j)
  unfold tHiR
  linarith

/-- On the `j`-th `t`-cell the `k`-th base lies in `[qLoR j k, qHiR j k]`. -/
theorem base_mem {j : Fin 8} {t : ℝ} (ht : t ∈ Set.Icc (tLoR j) (tHiR j)) (k : Fin 6) :
    qLoR j k ≤ base k t ∧ base k t ≤ qHiR j k := by
  have ht0 : 0 < t := lt_of_lt_of_le (tLoR_pos j) ht.1
  have ht1 : t ≤ 1 := le_trans ht.2 (tHiR_le_one j)
  have hlo0 : 0 < tLoR j := tLoR_pos j
  fin_cases k
  · simp only [qLoR, qHiR, base]
    exact ⟨oppositeBase_antitone ht0 ht.2 (tHiR_le_one j),
      oppositeBase_antitone hlo0 ht.1 ht1⟩
  · simp only [qLoR, qHiR, base]
    exact ⟨poleBase_mono (tLoR_pos j) ht.1, poleBase_mono ht0 ht.2⟩
  · simp only [qLoR, qHiR, base]
    have h := oppositeBase_antitone ht0 ht.2 (tHiR_le_one j)
    have h' := oppositeBase_antitone hlo0 ht.1 ht1
    exact ⟨by linarith, by linarith⟩
  · simp only [qLoR, qHiR, base]
    norm_num
  · simp only [qLoR, qHiR, base]
    norm_num
  · simp only [qLoR, qHiR, base]
    norm_num

/-! ### Bounding one term from the two enclosures -/

/-- For a positive coefficient, the term is bounded by the lower power bound times the upper
logarithm bound. -/
theorem term_bound_pos {c q u L U ℓ h : ℝ} (hc : 0 < c) (hL : 0 ≤ L)
    (hq : q ^ u ∈ Set.Icc L U) (hl : Real.log q ∈ Set.Icc ℓ h) (hh : h ≤ 0) :
    c * q ^ u * Real.log q ≤ c * L * h := by
  have hq0 : 0 ≤ q ^ u := le_trans hL hq.1
  have h1 : q ^ u * Real.log q ≤ q ^ u * h := mul_le_mul_of_nonneg_left hl.2 hq0
  have h2 : q ^ u * h ≤ L * h := mul_le_mul_of_nonpos_right hq.1 hh
  have h3 : c * (q ^ u * Real.log q) ≤ c * (L * h) :=
    mul_le_mul_of_nonneg_left (le_trans h1 h2) hc.le
  linarith

/-- For a negative coefficient, the term is bounded by the upper power bound times the lower
logarithm bound. -/
theorem term_bound_neg {c q u L U ℓ h : ℝ} (hc : c < 0) (hℓ : ℓ ≤ 0) (hL : 0 ≤ L)
    (hq : q ^ u ∈ Set.Icc L U) (hl : Real.log q ∈ Set.Icc ℓ h) :
    c * q ^ u * Real.log q ≤ c * U * ℓ := by
  have hq0 : 0 ≤ q ^ u := le_trans hL hq.1
  have h1 : q ^ u * ℓ ≤ q ^ u * Real.log q := mul_le_mul_of_nonneg_left hl.1 hq0
  have h2 : U * ℓ ≤ q ^ u * ℓ := mul_le_mul_of_nonpos_right hq.2 hℓ
  have h3 : c * (q ^ u * Real.log q) ≤ c * (U * ℓ) :=
    mul_le_mul_of_nonpos_left (le_trans h2 h1) hc.le
  linarith

/-! ### The grid covering the closed rectangle -/

/-- The `s`-cell endpoints `s_i = 15 + 25 i / 4096`. -/
def sLoR (i : Fin 8) : ℝ := 15 + 25 * (i : ℝ) / 4096

/-- The upper `s`-cell endpoint `s_{i+1} = 15 + 25 (i + 1) / 4096`. -/
def sHiR (i : Fin 8) : ℝ := 15 + 25 * ((i : ℝ) + 1) / 4096

/-- The `s`-cell containing a given parameter. -/
def sCell (s : ℝ) : Fin 8 :=
  if s ≤ sLoR 1 then 0
  else if s ≤ sLoR 2 then 1
  else if s ≤ sLoR 3 then 2
  else if s ≤ sLoR 4 then 3
  else if s ≤ sLoR 5 then 4
  else if s ≤ sLoR 6 then 5
  else if s ≤ sLoR 7 then 6
  else 7

/-- The `t`-cell containing a given parameter. -/
def tCell (t : ℝ) : Fin 8 :=
  if t ≤ tLoR 1 then 0
  else if t ≤ tLoR 2 then 1
  else if t ≤ tLoR 3 then 2
  else if t ≤ tLoR 4 then 3
  else if t ≤ tLoR 5 then 4
  else if t ≤ tLoR 6 then 5
  else if t ≤ tLoR 7 then 6
  else 7

theorem sPlus_eq : sPlus = sHiR 7 := by
  unfold sPlus sHiR
  norm_num

theorem criticalInterval_lo : (55 / 64 : ℝ) = tLoR 0 := by
  unfold tLoR
  norm_num

theorem criticalInterval_hi : (56 / 64 : ℝ) = tHiR 7 := by
  unfold tHiR
  norm_num

theorem s_mem_sCell {s : ℝ} (hs : s ∈ Set.Icc 15 sPlus) :
    s ∈ Set.Icc (sLoR (sCell s)) (sHiR (sCell s)) := by
  have hsp : sPlus = 15 + 25 * ((7 : ℝ) + 1) / 4096 := by
    unfold sPlus
    norm_num
  have hs1 : 15 ≤ s := hs.1
  have hs2 : s ≤ sPlus := hs.2
  unfold sCell
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  all_goals
    simp [sLoR, sHiR] at *
    constructor <;> linarith

theorem t_mem_tCell {t : ℝ} (ht : t ∈ criticalInterval) :
    t ∈ Set.Icc (tLoR (tCell t)) (tHiR (tCell t)) := by
  have hlo : (55 / 64 : ℝ) = tLoR 0 := criticalInterval_lo
  have hhi : (56 / 64 : ℝ) = tHiR 7 := criticalInterval_hi
  have ht1 : tLoR 0 ≤ t := by
    unfold criticalInterval at ht
    linarith [ht.1, hlo]
  have ht2 : t ≤ tHiR 7 := by
    unfold criticalInterval at ht
    linarith [ht.2, hhi]
  unfold tCell
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  all_goals
    simp [tLoR, tHiR] at *
    constructor <;> linarith

/-! ### The cell inequality -/

/-- If the six terms are bounded by the certified rational expressions and the certified sum is
negative, then `½ Σ_k c_k q_k ^ u log q_k < 0`. -/
theorem cell_bound {t s : ℝ} {i j : Fin 8}
    {L U : Fin 8 → Fin 8 → Fin 6 → ℝ} {ℓ h : Fin 8 → Fin 6 → ℝ}
    (hrpow : ∀ k : Fin 6, base k t ^ (s / 2) ∈ Set.Icc (L i j k) (U i j k))
    (hlog : ∀ k : Fin 6, Real.log (base k t) ∈ Set.Icc (ℓ j k) (h j k))
    (hL : ∀ k : Fin 6, 0 ≤ L i j k) (hh : ∀ k : Fin 6, h j k ≤ 0) (hℓ : ∀ k : Fin 6, ℓ j k ≤ 0)
    (hneg : 2 * L i j 0 * h j 0 + 4 * L i j 1 * h j 1 + 4 * L i j 2 * h j 2 -
      6 * U i j 3 * ℓ j 3 - 3 * U i j 4 * ℓ j 4 - U i j 5 * ℓ j 5 < 0) :
    (1 / 2 : ℝ) * ∑ k : Fin 6, coeff k * base k t ^ (s / 2) * Real.log (base k t) < 0 := by
  have b0 := term_bound_pos (c := 2) (q := base 0 t) (u := s / 2) (L := L i j 0) (U := U i j 0)
    (ℓ := ℓ j 0) (h := h j 0) (by norm_num) (hL 0) (hrpow 0) (hlog 0) (hh 0)
  have b1 := term_bound_pos (c := 4) (q := base 1 t) (u := s / 2) (L := L i j 1) (U := U i j 1)
    (ℓ := ℓ j 1) (h := h j 1) (by norm_num) (hL 1) (hrpow 1) (hlog 1) (hh 1)
  have b2 := term_bound_pos (c := 4) (q := base 2 t) (u := s / 2) (L := L i j 2) (U := U i j 2)
    (ℓ := ℓ j 2) (h := h j 2) (by norm_num) (hL 2) (hrpow 2) (hlog 2) (hh 2)
  have b3 := term_bound_neg (c := -6) (q := base 3 t) (u := s / 2) (L := L i j 3) (U := U i j 3)
    (ℓ := ℓ j 3) (h := h j 3) (by norm_num) (hℓ 3) (hL 3) (hrpow 3) (hlog 3)
  have b4 := term_bound_neg (c := -3) (q := base 4 t) (u := s / 2) (L := L i j 4) (U := U i j 4)
    (ℓ := ℓ j 4) (h := h j 4) (by norm_num) (hℓ 4) (hL 4) (hrpow 4) (hlog 4)
  have b5 := term_bound_neg (c := -1) (q := base 5 t) (u := s / 2) (L := L i j 5) (U := U i j 5)
    (ℓ := ℓ j 5) (h := h j 5) (by norm_num) (hℓ 5) (hL 5) (hrpow 5) (hlog 5)
  rw [Fin.sum_univ_six]
  simp [coeff]
  linarith

end FivePointEnergy.Tasks.G4.Task_G4_5
