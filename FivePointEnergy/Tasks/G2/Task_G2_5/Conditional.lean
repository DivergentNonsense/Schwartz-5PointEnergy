module

public import FivePointEnergy.TaskStatements.G2
import FivePointEnergy.Tasks.G0.Task_G0_4.Auxiliary
import FivePointEnergy.Tasks.G2.Task_G2_1
import FivePointEnergy.Tasks.G2.Task_G2_6
import FivePointEnergy.Prerequisites.TumanovInput
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # G2-5: the strict local comparison on the closed cube (conditional)

Partial delivery for G2-5 (Schwartz v4 §§5.2–5.5, §3.3). `proof_of_inputs : G2_2 → G2_3 →
TumanovMinimum → G2_5` uses the merged G2-1 (smoothness, stationary centre) and G2-6
(seventh-order bound on the cube). The first milestone is `localStrict_g4 : G2_2 → G2_3 →
LocalStrict .g4`.

**Route.** For `q ∈ localCube` with `v = q - ξ₀ ≠ 0`, put `g(t) = F(ξ₀ + t v)`.

* `g⁽ᵏ⁾(t) = DᵏF(ξ₀ + t v)[v, …, v]` (`iteratedDeriv_line`). Expanding `v` along the coordinate
  directions gives `|g⁽ᵏ⁾| ≤ Sᵏ · max |∂ᴵF|`, where `S = ∑ᵢ |vᵢ| ≤ taylorScale = 7·2⁻¹⁷`
  (`abs_iteratedFDeriv_le`).
* Taylor's formula of order seven with Lagrange remainder on `[0, 1]` (`taylor_seven`) gives
  `g(1) - g(0) = g'(0) + g''(0)/2 + ∑_{k=3}^{6} g⁽ᵏ⁾(0)/k! + g⁽⁷⁾(τ)/7!`.
* The terms are controlled as follows.
  - `g'(0) = 0` (G2-1).
  - `g''(0) = vᵀHv > 39 |v|²` (G2-2).
  - Orders `3, …, 6` use the centre bounds of G2-3, and order `7` the bound `a⁴M/24 < 37664` of
    G2-6.
  - Every term of order at least three is at most `a·S²` times a constant, and together they are
    at most `0.42 S² ≤ 2.93 |v|²`.
  - Hence `g(1) - g(0) > (39/2 - 2.93) |v|² > 0` (`center_lt`).

This replaces the Hessian perturbation estimate `49h·83782 < 39` of the paper by a single Taylor
expansion along the segment, with a wider margin.

The four computed potentials give `LocalStrict` directly; `scaledG10Sharp` is `G₁₀^♯ / 32`. For
`G₅ = G₅^♭ + 25 G₁` the weak `G₁` comparison `energy_G1_tbp_le` is used, and for
`G₁₀^♯♯ = G₁₀^♯ + 15 G₅ + 34 G₂` the `G₂` comparison of `TumanovMinimum`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FivePointEnergy.Tasks.G2.Task_G2_5.Conditional

open FivePointEnergy FivePointEnergy.Contracts FivePointEnergy.TaskStatements.G2

/-! ## Derivatives along a line -/

theorem iteratedDeriv_line {F : Coordinates → ℝ} (hF : ContDiff ℝ ⊤ F) (c v : Coordinates)
    (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ => F (c + s • v)) t =
      iteratedFDeriv ℝ k F (c + t • v) (fun _ => v) := by
  set L : ℝ →L[ℝ] Coordinates := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v
  have hL : ∀ s, L s = s • v := fun s => by simp [L]
  have hfun : (fun s : ℝ => F (c + s • v)) = (fun z => F (c + z)) ∘ L := by
    funext s
    simp [hL]
  have hG : ContDiff ℝ ⊤ (fun z => F (c + z)) := hF.comp (contDiff_const.add contDiff_id)
  rw [iteratedDeriv_eq_iteratedFDeriv, hfun,
    ContinuousLinearMap.iteratedFDeriv_comp_right L hG t le_top]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hL, one_smul]
  rw [iteratedFDeriv_comp_add_left]

theorem coord_expand (v : Coordinates) : v = ∑ i, v i • coordDirection i := by
  ext j
  simp [coordDirection, Pi.single_apply]

theorem iteratedFDeriv_expand (F : Coordinates → ℝ) (q v : Coordinates) (k : ℕ) :
    iteratedFDeriv ℝ k F q (fun _ => v) =
      ∑ r : Fin k → Fin 7, (∏ j, v (r j)) * mixedPartial r F q := by
  conv_lhs => rw [show (fun _ : Fin k => v) = fun _ => ∑ i, v i • coordDirection i from
    funext fun _ => coord_expand v]
  rw [ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
  rfl

theorem abs_iteratedFDeriv_le {F : Coordinates → ℝ} {q : Coordinates} {k : ℕ} {M : ℝ}
    (hM : ∀ r : Fin k → Fin 7, |mixedPartial r F q| ≤ M) (v : Coordinates) :
    |iteratedFDeriv ℝ k F q (fun _ => v)| ≤ M * (∑ i, |v i|) ^ k := by
  rw [iteratedFDeriv_expand]
  calc |∑ r : Fin k → Fin 7, (∏ j, v (r j)) * mixedPartial r F q|
      ≤ ∑ r : Fin k → Fin 7, |(∏ j, v (r j)) * mixedPartial r F q| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r : Fin k → Fin 7, (∏ j, |v (r j)|) * M := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [abs_mul, Finset.abs_prod]
        exact mul_le_mul_of_nonneg_left (hM r) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    _ = M * (∑ i, |v i|) ^ k := by
        rw [← Finset.sum_mul, mul_comm, ← Fintype.prod_sum (fun (_ : Fin k) (i : Fin 7) => |v i|),
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ## Taylor's formula of order seven on `[0, 1]` -/

theorem taylor_seven {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g) :
    ∃ τ ∈ Set.Ioo (0 : ℝ) 1,
      g 1 = ∑ k ∈ Finset.range 7, iteratedDeriv k g 0 / (k.factorial : ℝ) +
        iteratedDeriv 7 g τ / (Nat.factorial 7 : ℝ) := by
  obtain ⟨τ, hτ, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := g) (x₀ := 0) (x := 1)
    (n := 6) (by norm_num) (hg.of_le le_top).contDiffOn
  have hIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have hIoo : Set.uIoo (0 : ℝ) 1 = Set.Ioo 0 1 := Set.uIoo_of_le zero_le_one
  rw [hIoo] at hτ
  refine ⟨τ, hτ, ?_⟩
  rw [taylor_within_apply, hIcc] at h
  have hw : ∀ k, iteratedDerivWithin k g (Set.Icc 0 1) 0 = iteratedDeriv k g 0 := fun k =>
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hg.of_le le_top).contDiffAt (Set.left_mem_Icc.mpr zero_le_one)
  simp only [hw, sub_zero, one_pow, mul_one, smul_eq_mul] at h
  have hsum : ∑ k ∈ Finset.range 7, ((k.factorial : ℝ))⁻¹ * iteratedDeriv k g 0 =
      ∑ k ∈ Finset.range 7, iteratedDeriv k g 0 / (k.factorial : ℝ) :=
    Finset.sum_congr rfl fun k _ => by ring
  rw [hsum] at h
  linarith

/-! ## The strict local comparison -/

theorem taylorScale_eq : taylorScale = 7 / 131072 := by
  norm_num [taylorScale]

/-- The analytic step of §5: stationarity, the Hessian margin `39`, the centre bounds of orders
three to six and the uniform seventh-order bound on the cube give a strict minimum at the
centre. -/
theorem center_lt {F : Coordinates → ℝ} (hF : ContDiff ℝ ⊤ F)
    (hstat : ∀ i : Fin 7, mixedPartial (fun _ : Fin 1 => i) F tbpCenter = 0)
    (hhess : ∀ v : Coordinates, v ≠ 0 → 39 * (∑ i : Fin 7, v i ^ 2) <
      ∑ i : Fin 7, ∑ j : Fin 7, v i * mixedPartial ![i, j] F tbpCenter * v j)
    (h3 : ∀ I : Fin 3 → Fin 7, |mixedPartial I F tbpCenter| < 45893)
    (hhigh : ∀ (j : Fin 3) (I : Fin (j.val + 4) → Fin 7),
      taylorScale ^ (j.val + 1) * |mixedPartial I F tbpCenter| / ((j.val + 1).factorial : ℝ) < 75)
    {M : ℝ} (hM0 : 0 ≤ M) (hMsmall : taylorScale ^ 4 * M / 24 < 37664)
    (h7 : ∀ (I : Fin 7 → Fin 7) (q : Coordinates), q ∈ localCube → |mixedPartial I F q| ≤ M)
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
  obtain ⟨τ, hτ, htaylor⟩ := taylor_seven hg
  have hg0 : iteratedDeriv 0 g 0 = F c := by simp [g]
  have hg1 : g 1 = F q := by simp [g, hcv]
  -- coordinates of `v`
  have hvi : ∀ i, |v i| ≤ 1 / 2 ^ 17 := by
    intro i
    have := hq i
    simpa [hvdef, hc] using this
  have ha : taylorScale = 7 / 131072 := taylorScale_eq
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
  -- the seven Taylor coefficients
  have d1 : iteratedDeriv 1 g 0 = 0 := by
    rw [hd0, iteratedFDeriv_expand]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hr : r = fun _ => r 0 := funext fun j => by fin_cases j; rfl
    rw [hr, hstat, mul_zero]
  have d2 : 39 * T < iteratedDeriv 2 g 0 := by
    rw [hd0, iteratedFDeriv_expand]
    have hsum : ∑ r : Fin 2 → Fin 7, (∏ j, v (r j)) * mixedPartial r F c =
        ∑ i : Fin 7, ∑ j : Fin 7, v i * mixedPartial ![i, j] F c * v j := by
      rw [← (finTwoArrowEquiv (Fin 7)).symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [finTwoArrowEquiv_symm_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    rw [hsum]
    exact hhess v hv
  have d3 : |iteratedDeriv 3 g 0| ≤ 45893 * S ^ 3 := by
    rw [hd0]
    exact abs_iteratedFDeriv_le (fun r => (h3 r).le) v
  have hapos : 0 < taylorScale := by rw [ha]; norm_num
  have d4 : |iteratedDeriv 4 g 0| ≤ 75 / taylorScale * S ^ 4 := by
    rw [hd0]
    refine abs_iteratedFDeriv_le (fun r => ?_) v
    have h := hhigh 0 r
    simp only [Fin.val_zero, zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ hapos]
    linarith
  have d5 : |iteratedDeriv 5 g 0| ≤ 150 / taylorScale ^ 2 * S ^ 5 := by
    rw [hd0]
    refine abs_iteratedFDeriv_le (fun r => ?_) v
    have h := hhigh 1 r
    simp only [Fin.val_one, Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat] at h
    rw [le_div_iff₀ (by positivity)]
    linarith
  have d6 : |iteratedDeriv 6 g 0| ≤ 450 / taylorScale ^ 3 * S ^ 6 := by
    rw [hd0]
    refine abs_iteratedFDeriv_le (fun r => ?_) v
    have h := hhigh 2 r
    simp only [Fin.val_two, Nat.reduceAdd, Nat.factorial, Nat.succ_eq_add_one, Nat.cast_ofNat,
      Nat.reduceMul] at h
    rw [le_div_iff₀ (by positivity)]
    linarith
  have d7 : |iteratedDeriv 7 g τ| ≤ M * S ^ 7 := by
    rw [hderiv]
    refine abs_iteratedFDeriv_le (fun r => h7 r _ ?_) v
    intro i
    have hτi : |τ * v i| ≤ |v i| := by
      rw [abs_mul, abs_of_pos hτ.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hτ.2.le
    have : (c + τ • v) i - c i = τ * v i := by simp
    rw [this]
    exact hτi.trans (hvi i)
  -- every term of order at least three is at most a fixed multiple of `S²`
  have hS2 : 0 ≤ S ^ 2 := sq_nonneg S
  have e3 : 45893 * S ^ 3 ≤ 45893 * taylorScale * S ^ 2 := by
    have : S ^ 3 ≤ taylorScale * S ^ 2 := by
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_right hS hS2
    nlinarith
  have e4 : 75 / taylorScale * S ^ 4 ≤ 75 * taylorScale * S ^ 2 := by
    have : S ^ 4 ≤ taylorScale ^ 2 * S ^ 2 := by
      have hS2' : S ^ 2 ≤ taylorScale ^ 2 := pow_le_pow_left₀ hS0 hS 2
      calc S ^ 4 = S ^ 2 * S ^ 2 := by ring
        _ ≤ taylorScale ^ 2 * S ^ 2 := mul_le_mul_of_nonneg_right hS2' hS2
    rw [div_mul_eq_mul_div, div_le_iff₀ hapos]
    nlinarith
  have e5 : 150 / taylorScale ^ 2 * S ^ 5 ≤ 150 * taylorScale * S ^ 2 := by
    have : S ^ 5 ≤ taylorScale ^ 3 * S ^ 2 := by
      have hS3' : S ^ 3 ≤ taylorScale ^ 3 := pow_le_pow_left₀ hS0 hS 3
      calc S ^ 5 = S ^ 3 * S ^ 2 := by ring
        _ ≤ taylorScale ^ 3 * S ^ 2 := mul_le_mul_of_nonneg_right hS3' hS2
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have e6 : 450 / taylorScale ^ 3 * S ^ 6 ≤ 450 * taylorScale * S ^ 2 := by
    have : S ^ 6 ≤ taylorScale ^ 4 * S ^ 2 := by
      have hS4' : S ^ 4 ≤ taylorScale ^ 4 := pow_le_pow_left₀ hS0 hS 4
      calc S ^ 6 = S ^ 4 * S ^ 2 := by ring
        _ ≤ taylorScale ^ 4 * S ^ 2 := mul_le_mul_of_nonneg_right hS4' hS2
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have e7 : M * S ^ 7 ≤ 24 * 37664 * taylorScale * S ^ 2 := by
    have : S ^ 7 ≤ taylorScale ^ 5 * S ^ 2 := by
      have hS5' : S ^ 5 ≤ taylorScale ^ 5 := pow_le_pow_left₀ hS0 hS 5
      calc S ^ 7 = S ^ 5 * S ^ 2 := by ring
        _ ≤ taylorScale ^ 5 * S ^ 2 := mul_le_mul_of_nonneg_right hS5' hS2
    have hM' : taylorScale ^ 4 * M ≤ 24 * 37664 := by linarith
    calc M * S ^ 7 ≤ M * (taylorScale ^ 5 * S ^ 2) := mul_le_mul_of_nonneg_left this hM0
      _ = (taylorScale ^ 4 * M) * taylorScale * S ^ 2 := by ring
      _ ≤ (24 * 37664) * taylorScale * S ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ hS2
        exact mul_le_mul_of_nonneg_right hM' hapos.le
  -- assemble the Taylor expansion
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one,
    Nat.reduceMul, Nat.cast_one, zero_add] at htaylor
  rw [hg1, hg0, d1] at htaylor
  have hb3 := (abs_le.mp (d3.trans e3)).1
  have hb4 := (abs_le.mp (d4.trans e4)).1
  have hb5 := (abs_le.mp (d5.trans e5)).1
  have hb6 := (abs_le.mp (d6.trans e6)).1
  have hb7 := (abs_le.mp (d7.trans e7)).1
  rw [ha] at hb3 hb4 hb5 hb6 hb7
  nlinarith [d2, hST, hS2]

/-! ## The four computed potentials -/

/-- With G2-1 and G2-6 merged, the centre bounds of G2-2 and G2-3 give the strict comparison for
each computed potential on the closed cube. -/
theorem localEnergy_lt (h2 : G2_2) (h3 : G2_3) (a : LocalPotential) {q : Coordinates}
    (hq : q ∈ localCube) (hne : q ≠ tbpCenter) : localEnergy a tbpCenter < localEnergy a q := by
  obtain ⟨M, hM0, hMs, hM⟩ := Task_G2_6.proof.energy a
  exact center_lt (Task_G2_1.proof.smooth a) (Task_G2_1.proof.stationary a)
    (h2.positiveMargin a) (h3.third a) (h3.higher a) hM0 hMs hM hq hne

theorem localStrict_of_cube {F : ℝ → ℝ}
    (h : ∀ q ∈ localCube, q ≠ tbpCenter →
      avatarEnergy F (fromCoordinates tbpCenter) < avatarEnergy F (fromCoordinates q)) :
    ∀ p ∈ omega0, p ≠ fromCoordinates tbpCenter → energy F tbp < avatarEnergy F p := by
  rintro p ⟨q, hq, rfl⟩ hne
  have hq' : q ≠ tbpCenter := fun h' => hne (by rw [h'])
  have h' := h q hq hq'
  rwa [avatarEnergy, avatar_tbpCenter] at h'

theorem energy_div_const {n : ℕ} (F : ℝ → ℝ) (c : ℝ) (X : Config n) :
    energy (fun u => F u / c) X = energy F X / c := by
  simp only [energy, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- The first milestone, `LocalStrict .g4`. -/
theorem localStrict_g4 (h2 : G2_2) (h3 : G2_3) : LocalStrict .g4 :=
  localStrict_of_cube fun _ hq hne => localEnergy_lt h2 h3 .g4 hq hne

theorem localStrict_g5Flat (h2 : G2_2) (h3 : G2_3) : LocalStrict .g5Flat :=
  localStrict_of_cube fun _ hq hne => localEnergy_lt h2 h3 .g5Flat hq hne

theorem localStrict_g6 (h2 : G2_2) (h3 : G2_3) : LocalStrict .g6 :=
  localStrict_of_cube fun _ hq hne => localEnergy_lt h2 h3 .g6 hq hne

theorem localStrict_g10Sharp (h2 : G2_2) (h3 : G2_3) : LocalStrict .g10Sharp := by
  refine localStrict_of_cube fun q hq hne => ?_
  have h := localEnergy_lt h2 h3 .scaledG10Sharp hq hne
  simp only [localEnergy, avatarEnergy, LocalPotential.potential, energy_div_const] at h
  simp only [avatarEnergy]
  linarith

/-! ## The mixed potentials -/

theorem localStrict_g5 (h2 : G2_2) (h3 : G2_3) : LocalStrict .g5 := by
  intro p hp hne
  have h := localStrict_g5Flat h2 h3 p hp hne
  have h1 := energy_G1_tbp_le (avatar p)
  unfold avatarEnergy at h ⊢
  rw [G0.Task_G0_4.Auxiliary.energy_g5, G0.Task_G0_4.Auxiliary.energy_g5]
  linarith

theorem localStrict_g10SharpSharp (h2 : G2_2) (h3 : G2_3) (hT : TumanovMinimum) :
    LocalStrict .g10SharpSharp := by
  intro p hp hne
  have hs := localStrict_g10Sharp h2 h3 p hp hne
  have h5 := localStrict_g5 h2 h3 p hp hne
  have h2w := (hT (avatar p)).1
  unfold avatarEnergy at hs h5 ⊢
  rw [G0.Task_G0_4.Auxiliary.energy_g10SharpSharp, G0.Task_G0_4.Auxiliary.energy_g10SharpSharp]
  linarith

/-- G2-5 from the centre certificates of G2-2 and G2-3 and the `G₂` comparison of G1-10. -/
theorem proof_of_inputs (h2 : G2_2) (h3 : G2_3) (hT : TumanovMinimum) : G2_5 := by
  intro a
  cases a with
  | g4 => exact localStrict_g4 h2 h3
  | g5Flat => exact localStrict_g5Flat h2 h3
  | g5 => exact localStrict_g5 h2 h3
  | g6 => exact localStrict_g6 h2 h3
  | g10Sharp => exact localStrict_g10Sharp h2 h3
  | g10SharpSharp => exact localStrict_g10SharpSharp h2 h3 hT

end FivePointEnergy.Tasks.G2.Task_G2_5.Conditional
