module

public import FivePointEnergy.TaskStatements.G2
import FivePointEnergy.Tasks.G2.Task_G2_5.Conditional
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # G2-N: a strict local minimum from a Taylor expansion of order four

For `q ∈ localCube` with `v = q - ξ₀ ≠ 0`, put `g(t) = F(ξ₀ + t v)` and `S = ∑ᵢ |vᵢ|`, so that
`S ≤ a = taylorScale` and `S² ≤ 7 |v|²`. Taylor's formula with Lagrange remainder gives

`g(1) - g(0) = g'(0) + g''(0)/2 + g'''(0)/6 + g⁽⁴⁾(0)/24 + g⁽⁵⁾(τ)/120`.

With `g'(0) = 0`, `g''(0) ≥ λ |v|²`, centre bounds `M₃`, `M₄` for the third and fourth partials
and a bound `M₅` for the fifth partials on the cube, every term of order at least three is at
most `(a M₃/6 + a² M₄/24 + a³ M₅/120) S²`. If seven times this constant is below `λ/2`, the
difference is positive (`center_lt_five`).

The helpers along the segment (`iteratedDeriv_line`, `abs_iteratedFDeriv_le`) come from the
G2-5 module.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FivePointEnergy.Tasks.G2.Task_G2_N

open FivePointEnergy FivePointEnergy.TaskStatements.G2
open FivePointEnergy.Tasks.G2.Task_G2_5.Conditional (iteratedDeriv_line iteratedFDeriv_expand
  abs_iteratedFDeriv_le taylorScale_eq)

theorem taylor_five {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g) :
    ∃ τ ∈ Set.Ioo (0 : ℝ) 1,
      g 1 = ∑ k ∈ Finset.range 5, iteratedDeriv k g 0 / (k.factorial : ℝ) +
        iteratedDeriv 5 g τ / (Nat.factorial 5 : ℝ) := by
  obtain ⟨τ, hτ, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := g) (x₀ := 0) (x := 1)
    (n := 4) (by norm_num) (hg.of_le le_top).contDiffOn
  have hIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have hIoo : Set.uIoo (0 : ℝ) 1 = Set.Ioo 0 1 := Set.uIoo_of_le zero_le_one
  rw [hIoo] at hτ
  refine ⟨τ, hτ, ?_⟩
  rw [taylor_within_apply, hIcc] at h
  have hw : ∀ k, iteratedDerivWithin k g (Set.Icc 0 1) 0 = iteratedDeriv k g 0 := fun k =>
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hg.of_le le_top).contDiffAt (Set.left_mem_Icc.mpr zero_le_one)
  simp only [hw, sub_zero, one_pow, mul_one, smul_eq_mul] at h
  have hsum : ∑ k ∈ Finset.range 5, ((k.factorial : ℝ))⁻¹ * iteratedDeriv k g 0 =
      ∑ k ∈ Finset.range 5, iteratedDeriv k g 0 / (k.factorial : ℝ) :=
    Finset.sum_congr rfl fun k _ => by ring
  rw [hsum] at h
  linarith

/-- A strict minimum at the centre from stationarity, a Hessian margin `λ`, centre bounds of
orders three and four, and a fifth-order bound on the cube. -/
theorem center_lt_five {F : Coordinates → ℝ} (hF : ContDiff ℝ ⊤ F) {lam M3 M4 M5 : ℝ}
    (hstat : ∀ i : Fin 7, mixedPartial (fun _ : Fin 1 => i) F tbpCenter = 0)
    (hhess : ∀ v : Coordinates, lam * (∑ i : Fin 7, v i ^ 2) ≤
      ∑ i : Fin 7, ∑ j : Fin 7, v i * mixedPartial ![i, j] F tbpCenter * v j)
    (h3 : ∀ I : Fin 3 → Fin 7, |mixedPartial I F tbpCenter| ≤ M3)
    (h4 : ∀ I : Fin 4 → Fin 7, |mixedPartial I F tbpCenter| ≤ M4)
    (h5 : ∀ (I : Fin 5 → Fin 7) (q : Coordinates), q ∈ localCube → |mixedPartial I F q| ≤ M5)
    (hsmall : 7 * (taylorScale * M3 / 6 + taylorScale ^ 2 * M4 / 24 +
      taylorScale ^ 3 * M5 / 120) < lam / 2)
    {q : Coordinates} (hq : q ∈ localCube) (hne : q ≠ tbpCenter) :
    F tbpCenter < F q := by
  set c := tbpCenter with hc
  set v : Coordinates := q - c with hvdef
  have hv : v ≠ 0 := sub_ne_zero.mpr hne
  have hcv : c + v = q := by rw [hvdef]; abel
  let g : ℝ → ℝ := fun s => F (c + s • v)
  have hg : ContDiff ℝ ⊤ g := hF.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hderiv : ∀ k t, iteratedDeriv k g t = iteratedFDeriv ℝ k F (c + t • v) (fun _ => v) :=
    iteratedDeriv_line hF c v
  have hd0 : ∀ k, iteratedDeriv k g 0 = iteratedFDeriv ℝ k F c (fun _ => v) := by
    intro k
    rw [hderiv, zero_smul, add_zero]
  obtain ⟨τ, hτ, htaylor⟩ := taylor_five hg
  have hg0 : iteratedDeriv 0 g 0 = F c := by simp [g]
  have hg1 : g 1 = F q := by simp [g, hcv]
  -- the size of `v`
  have hvi : ∀ i, |v i| ≤ 1 / 2 ^ 17 := by
    intro i
    have := hq i
    simpa [hvdef, hc] using this
  have ha : taylorScale = 7 / 131072 := taylorScale_eq
  have hapos : 0 < taylorScale := by rw [ha]; norm_num
  set S := ∑ i, |v i| with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hS : S ≤ taylorScale := by
    rw [ha]
    calc S ≤ ∑ _i : Fin 7, (1 / 2 ^ 17 : ℝ) := Finset.sum_le_sum fun i _ => hvi i
      _ = 7 / 131072 := by norm_num
  set T := ∑ i, v i ^ 2 with hTdef
  have hST : S ^ 2 ≤ 7 * T := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |v i|) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sq_abs] at h
    rw [hSdef, hTdef]
    push_cast at h
    linarith
  have hT : 0 < T := by
    rcases (Finset.sum_nonneg fun i _ => sq_nonneg (v i) : 0 ≤ T).lt_or_eq with h | h
    · exact h
    · exfalso
      apply hv
      ext i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (v i)).mp h.symm i
        (Finset.mem_univ i)
      simpa using this
  -- the bounds are nonnegative
  have hM3 : 0 ≤ M3 := (abs_nonneg _).trans (h3 fun _ => 0)
  have hM4 : 0 ≤ M4 := (abs_nonneg _).trans (h4 fun _ => 0)
  have hM5 : 0 ≤ M5 := (abs_nonneg _).trans (h5 (fun _ => 0) c fun i => by simp [hc])
  -- the five Taylor coefficients
  have d1 : iteratedDeriv 1 g 0 = 0 := by
    rw [hd0, iteratedFDeriv_expand]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hr : r = fun _ => r 0 := funext fun j => by fin_cases j; rfl
    rw [hr, hstat, mul_zero]
  have d2 : lam * T ≤ iteratedDeriv 2 g 0 := by
    rw [hd0, iteratedFDeriv_expand]
    have hsum : ∑ r : Fin 2 → Fin 7, (∏ j, v (r j)) * mixedPartial r F c =
        ∑ i : Fin 7, ∑ j : Fin 7, v i * mixedPartial ![i, j] F c * v j := by
      rw [← (finTwoArrowEquiv (Fin 7)).symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [finTwoArrowEquiv_symm_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    rw [hsum]
    exact hhess v
  have d3 : |iteratedDeriv 3 g 0| ≤ M3 * S ^ 3 := by
    rw [hd0]
    exact abs_iteratedFDeriv_le h3 v
  have d4 : |iteratedDeriv 4 g 0| ≤ M4 * S ^ 4 := by
    rw [hd0]
    exact abs_iteratedFDeriv_le h4 v
  have d5 : |iteratedDeriv 5 g τ| ≤ M5 * S ^ 5 := by
    rw [hderiv]
    refine abs_iteratedFDeriv_le (fun r => h5 r _ ?_) v
    intro i
    have hτi : |τ * v i| ≤ |v i| := by
      rw [abs_mul, abs_of_pos hτ.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hτ.2.le
    have : (c + τ • v) i - c i = τ * v i := by simp
    rw [this]
    exact hτi.trans (hvi i)
  -- every term of order at least three is at most a multiple of `S²`
  have hS2 : 0 ≤ S ^ 2 := sq_nonneg S
  have e3 : M3 * S ^ 3 ≤ M3 * taylorScale * S ^ 2 := by
    have : S ^ 3 ≤ taylorScale * S ^ 2 := by
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_right hS hS2
    calc M3 * S ^ 3 ≤ M3 * (taylorScale * S ^ 2) := mul_le_mul_of_nonneg_left this hM3
      _ = M3 * taylorScale * S ^ 2 := by ring
  have e4 : M4 * S ^ 4 ≤ M4 * taylorScale ^ 2 * S ^ 2 := by
    have : S ^ 4 ≤ taylorScale ^ 2 * S ^ 2 := by
      calc S ^ 4 = S ^ 2 * S ^ 2 := by ring
        _ ≤ taylorScale ^ 2 * S ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hS0 hS 2) hS2
    calc M4 * S ^ 4 ≤ M4 * (taylorScale ^ 2 * S ^ 2) := mul_le_mul_of_nonneg_left this hM4
      _ = M4 * taylorScale ^ 2 * S ^ 2 := by ring
  have e5 : M5 * S ^ 5 ≤ M5 * taylorScale ^ 3 * S ^ 2 := by
    have : S ^ 5 ≤ taylorScale ^ 3 * S ^ 2 := by
      calc S ^ 5 = S ^ 3 * S ^ 2 := by ring
        _ ≤ taylorScale ^ 3 * S ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hS0 hS 3) hS2
    calc M5 * S ^ 5 ≤ M5 * (taylorScale ^ 3 * S ^ 2) := mul_le_mul_of_nonneg_left this hM5
      _ = M5 * taylorScale ^ 3 * S ^ 2 := by ring
  -- assemble the Taylor expansion
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one,
    Nat.reduceMul, Nat.cast_one, zero_add] at htaylor
  rw [hg1, hg0, d1] at htaylor
  have hb3 := (abs_le.mp (d3.trans e3)).1
  have hb4 := (abs_le.mp (d4.trans e4)).1
  have hb5 := (abs_le.mp (d5.trans e5)).1
  set E := taylorScale * M3 / 6 + taylorScale ^ 2 * M4 / 24 + taylorScale ^ 3 * M5 / 120
    with hEdef
  have hE0 : 0 ≤ E := by positivity
  have hES : E * S ^ 2 ≤ E * (7 * T) := mul_le_mul_of_nonneg_left hST hE0
  have hgap : 0 < (lam / 2 - 7 * E) * T := mul_pos (by linarith) hT
  have hlow : F c + lam * T / 2 - E * S ^ 2 ≤ F q := by
    rw [htaylor, hEdef]
    push_cast at hb3 hb4 hb5 ⊢
    nlinarith [d2]
  nlinarith [hlow, hES, hgap]

end FivePointEnergy.Tasks.G2.Task_G2_N
