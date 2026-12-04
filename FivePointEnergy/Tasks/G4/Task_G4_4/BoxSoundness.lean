module

public import FivePointEnergy.TaskStatements.Numerics.G4
import FivePointEnergy.Geometry.TBP
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G4-4: the common closed-box theorem

Delivery for `FivePointEnergy.Tasks.G4.Task_G4_4.BoxSoundness.proof`, target path
`FivePointEnergy/Tasks/G4/Task_G4_4/BoxSoundness.lean`.

`TaskStatements.Numerics.G4.BoxSoundness`: from the energy formula `G4_1` and the two
second-derivative bounds `G4_3`, `G4_8`, obtain `BoxResults`, whose first field is the
vertex remainder
`theta sv xv yv - ((s₁ - s₀) ^ 2 / 512 + side ^ 2) ≤ theta s x y`.

## Method

* `vertex_lower_bound` is the one-variable input: a `C²` function on `[a, b]` with
  `|g''| ≤ L` satisfies `min (g a) (g b) - L (b - a) ^ 2 / 8 ≤ g x` for every `x ∈ [a, b]`.
  The proof takes a minimiser of `g` on `[a, b]`, applies Fermat's theorem at an interior
  minimiser, and bounds both endpoint values by the Lagrange form of Taylor's theorem
  (`taylor_mean_remainder_lagrange_iteratedDeriv`). The nearer endpoint is at distance at
  most `(b - a) / 2`, which gives the constant `L (b - a) ^ 2 / 8`.
* `theta_eq` turns `G4_1.axis_formula` and `energy_tbp` into an explicit formula for `theta`
  at positive arguments. Each slice is `C²` on the positive half-line because every base is a
  positive smooth function there (`contDiffOn_oppositeBase`, `contDiffOn_poleBase`,
  `contDiffOn_crossBase_right`, `contDiffOn_crossBase_left`) and `x ↦ base x ^ p` is `C²`
  for a nonzero base.
* `vertex_remainder` applies `vertex_lower_bound` three times, in the `x`, `y` and `s`
  directions, with `L = 4`, `L = 4` and `L = 1 / 64`.
-/

namespace FivePointEnergy.Tasks.G4.Task_G4_4.BoxSoundness

open FivePointEnergy FivePointEnergy.TaskStatements.G4
  FivePointEnergy.TaskStatements.Numerics.G4

public abbrev Statement : Prop := FivePointEnergy.TaskStatements.Numerics.G4.BoxSoundness

/-! ### Positivity of the three bases -/

private theorem oppositeBase_pos {x : ℝ} (hx : 0 < x) : 0 < oppositeBase x := by
  unfold oppositeBase
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
  positivity

private theorem poleBase_pos (x : ℝ) : 0 < poleBase x := by
  unfold poleBase
  positivity

private theorem crossBase_pos {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) : 0 < crossBase x y := by
  unfold crossBase
  have hxy : 0 < x ^ 2 + y ^ 2 := by
    rcases h with hx | hy
    · have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
      positivity
    · have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
      positivity
  positivity

/-! ### Smoothness of the three bases on the positive half-line -/

private theorem contDiffOn_oppositeBase : ContDiffOn ℝ 2 oppositeBase (Set.Ioi 0) := by
  unfold oppositeBase
  refine ContDiffOn.div ?_ ?_ ?_
  · exact (contDiffOn_const.add (contDiffOn_id.pow 2)).pow 2
  · exact contDiffOn_const.mul (contDiffOn_id.pow 2)
  · intro x hx
    have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
    have h : 0 < 16 * x ^ 2 := by positivity
    exact h.ne'

private theorem contDiffOn_poleBase : ContDiffOn ℝ 2 poleBase (Set.Ioi 0) := by
  unfold poleBase
  exact (contDiffOn_const.add (contDiffOn_id.pow 2)).div_const 4

private theorem contDiffOn_crossBase_right (y : ℝ) :
    ContDiffOn ℝ 2 (fun x => crossBase x y) (Set.Ioi 0) := by
  unfold crossBase
  refine ContDiffOn.div ?_ ?_ ?_
  · exact (contDiffOn_const.add (contDiffOn_id.pow 2)).mul contDiffOn_const
  · exact contDiffOn_const.mul ((contDiffOn_id.pow 2).add contDiffOn_const)
  · intro x hx
    have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
    have h : 0 < 4 * (x ^ 2 + y ^ 2) := by positivity
    exact h.ne'

private theorem contDiffOn_crossBase_left (x : ℝ) :
    ContDiffOn ℝ 2 (fun y => crossBase x y) (Set.Ioi 0) := by
  unfold crossBase
  refine ContDiffOn.div ?_ ?_ ?_
  · exact contDiffOn_const.mul (contDiffOn_const.add (contDiffOn_id.pow 2))
  · exact contDiffOn_const.mul (contDiffOn_const.add (contDiffOn_id.pow 2))
  · intro y hy
    have hy2 : 0 < y ^ 2 := sq_pos_of_pos hy
    have h : 0 < 4 * (x ^ 2 + y ^ 2) := by positivity
    exact h.ne'

/-! ### The exponent direction -/

private theorem contDiff_rpow_half {q : ℝ} (hq : 0 < q) :
    ContDiff ℝ 2 (fun u : ℝ => q ^ (u / 2)) :=
  contDiff_const.rpow (contDiff_id.div_const 2) fun _ => hq.ne'

private theorem contDiff_rpow_neg_half {q : ℝ} (hq : 0 < q) :
    ContDiff ℝ 2 (fun u : ℝ => q ^ (-u / 2)) :=
  contDiff_const.rpow (contDiff_id.neg.div_const 2) fun _ => hq.ne'

/-! ### The explicit formula for `theta` at positive arguments -/

private theorem theta_eq (geometry : G4_1) {s x y : ℝ} (hs : 0 < s) (hx : 0 < x) (hy : 0 < y) :
    theta s x y =
      oppositeBase x ^ (s / 2) + oppositeBase y ^ (s / 2) +
      (2 * poleBase x ^ (s / 2) + 2 * poleBase y ^ (s / 2) + 4 * crossBase x y ^ (s / 2)) -
      (6 * (2 : ℝ) ^ (-s / 2) + 3 * (3 : ℝ) ^ (-s / 2) + (4 : ℝ) ^ (-s / 2)) := by
  unfold theta
  rw [geometry.axis_formula x y s hx hy hs, energy_tbp]
  unfold otherPairEnergy
  simp only [riesz, hs, ite_true]

/-! ### Smoothness of the three slices -/

private theorem contDiffOn_theta_x (geometry : G4_1) {s y : ℝ} (hs : 0 < s) (hy : 0 < y) :
    ContDiffOn ℝ 2 (fun x => theta s x y) (Set.Ioi 0) := by
  have hop : ContDiffOn ℝ 2 (fun x => oppositeBase x ^ (s / 2)) (Set.Ioi 0) :=
    contDiffOn_oppositeBase.rpow_const_of_ne fun x hx => (oppositeBase_pos hx).ne'
  have hopc : ContDiffOn ℝ 2 (fun _ : ℝ => oppositeBase y ^ (s / 2)) (Set.Ioi 0) :=
    contDiffOn_const.rpow_const_of_ne fun _ _ => (oppositeBase_pos hy).ne'
  have hpb : ContDiffOn ℝ 2 (fun x => 2 * poleBase x ^ (s / 2)) (Set.Ioi 0) :=
    contDiffOn_const.mul
      (contDiffOn_poleBase.rpow_const_of_ne fun x _ => (poleBase_pos x).ne')
  have hpbc : ContDiffOn ℝ 2 (fun _ : ℝ => 2 * poleBase y ^ (s / 2)) (Set.Ioi 0) :=
    contDiffOn_const.mul
      (contDiffOn_const.rpow_const_of_ne fun _ _ => (poleBase_pos y).ne')
  have hcb : ContDiffOn ℝ 2 (fun x => 4 * crossBase x y ^ (s / 2)) (Set.Ioi 0) :=
    contDiffOn_const.mul ((contDiffOn_crossBase_right y).rpow_const_of_ne fun x hx =>
      (crossBase_pos (Or.inl (ne_of_gt hx))).ne')
  have hconst : ContDiffOn ℝ 2 (fun _ : ℝ =>
      6 * (2 : ℝ) ^ (-s / 2) + 3 * (3 : ℝ) ^ (-s / 2) + (4 : ℝ) ^ (-s / 2)) (Set.Ioi 0) :=
    contDiffOn_const
  have hfull : ContDiffOn ℝ 2 (fun x =>
      oppositeBase x ^ (s / 2) + oppositeBase y ^ (s / 2) +
      (2 * poleBase x ^ (s / 2) + 2 * poleBase y ^ (s / 2) + 4 * crossBase x y ^ (s / 2)) -
      (6 * (2 : ℝ) ^ (-s / 2) + 3 * (3 : ℝ) ^ (-s / 2) + (4 : ℝ) ^ (-s / 2)))
      (Set.Ioi 0) :=
    ((hop.add hopc).add ((hpb.add hpbc).add hcb)).sub hconst
  exact hfull.congr fun x hx => theta_eq geometry hs hx hy

private theorem contDiffOn_theta_y (geometry : G4_1) {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    ContDiffOn ℝ 2 (fun y => theta s x y) (Set.Ioi 0) := by
  have hop : ContDiffOn ℝ 2 (fun _ : ℝ => oppositeBase x ^ (s / 2)) (Set.Ioi 0) :=
    contDiffOn_const.rpow_const_of_ne fun _ _ => (oppositeBase_pos hx).ne'
  have hopc : ContDiffOn ℝ 2 (fun y => oppositeBase y ^ (s / 2)) (Set.Ioi 0) :=
    contDiffOn_oppositeBase.rpow_const_of_ne fun y hy => (oppositeBase_pos hy).ne'
  have hpb : ContDiffOn ℝ 2 (fun _ : ℝ => 2 * poleBase x ^ (s / 2)) (Set.Ioi 0) :=
    contDiffOn_const.mul
      (contDiffOn_const.rpow_const_of_ne fun _ _ => (poleBase_pos x).ne')
  have hpbc : ContDiffOn ℝ 2 (fun y => 2 * poleBase y ^ (s / 2)) (Set.Ioi 0) :=
    contDiffOn_const.mul
      (contDiffOn_poleBase.rpow_const_of_ne fun y _ => (poleBase_pos y).ne')
  have hcb : ContDiffOn ℝ 2 (fun y => 4 * crossBase x y ^ (s / 2)) (Set.Ioi 0) :=
    contDiffOn_const.mul ((contDiffOn_crossBase_left x).rpow_const_of_ne fun y hy =>
      (crossBase_pos (Or.inr (ne_of_gt hy))).ne')
  have hconst : ContDiffOn ℝ 2 (fun _ : ℝ =>
      6 * (2 : ℝ) ^ (-s / 2) + 3 * (3 : ℝ) ^ (-s / 2) + (4 : ℝ) ^ (-s / 2)) (Set.Ioi 0) :=
    contDiffOn_const
  have hfull : ContDiffOn ℝ 2 (fun y =>
      oppositeBase x ^ (s / 2) + oppositeBase y ^ (s / 2) +
      (2 * poleBase x ^ (s / 2) + 2 * poleBase y ^ (s / 2) + 4 * crossBase x y ^ (s / 2)) -
      (6 * (2 : ℝ) ^ (-s / 2) + 3 * (3 : ℝ) ^ (-s / 2) + (4 : ℝ) ^ (-s / 2)))
      (Set.Ioi 0) :=
    ((hop.add hopc).add ((hpb.add hpbc).add hcb)).sub hconst
  exact hfull.congr fun y hy => theta_eq geometry hs hx hy

private theorem contDiffOn_theta_s (geometry : G4_1) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ContDiffOn ℝ 2 (fun s => theta s x y) (Set.Ioi 0) := by
  have hop : ContDiff ℝ 2 (fun u : ℝ => oppositeBase x ^ (u / 2)) :=
    contDiff_rpow_half (oppositeBase_pos hx)
  have hopc : ContDiff ℝ 2 (fun u : ℝ => oppositeBase y ^ (u / 2)) :=
    contDiff_rpow_half (oppositeBase_pos hy)
  have hpb : ContDiff ℝ 2 (fun u : ℝ => 2 * poleBase x ^ (u / 2)) :=
    contDiff_const.mul (contDiff_rpow_half (poleBase_pos x))
  have hpbc : ContDiff ℝ 2 (fun u : ℝ => 2 * poleBase y ^ (u / 2)) :=
    contDiff_const.mul (contDiff_rpow_half (poleBase_pos y))
  have hcb : ContDiff ℝ 2 (fun u : ℝ => 4 * crossBase x y ^ (u / 2)) :=
    contDiff_const.mul (contDiff_rpow_half (crossBase_pos (Or.inl (ne_of_gt hx))))
  have h6 : ContDiff ℝ 2 (fun u : ℝ => 6 * (2 : ℝ) ^ (-u / 2)) :=
    contDiff_const.mul (contDiff_rpow_neg_half (by norm_num))
  have h3 : ContDiff ℝ 2 (fun u : ℝ => 3 * (3 : ℝ) ^ (-u / 2)) :=
    contDiff_const.mul (contDiff_rpow_neg_half (by norm_num))
  have h4 : ContDiff ℝ 2 (fun u : ℝ => (4 : ℝ) ^ (-u / 2)) :=
    contDiff_rpow_neg_half (by norm_num)
  have hfull : ContDiff ℝ 2 (fun u : ℝ =>
      oppositeBase x ^ (u / 2) + oppositeBase y ^ (u / 2) +
      (2 * poleBase x ^ (u / 2) + 2 * poleBase y ^ (u / 2) + 4 * crossBase x y ^ (u / 2)) -
      (6 * (2 : ℝ) ^ (-u / 2) + 3 * (3 : ℝ) ^ (-u / 2) + (4 : ℝ) ^ (-u / 2))) :=
    ((hop.add hopc).add ((hpb.add hpbc).add hcb)).sub ((h6.add h3).add h4)
  exact hfull.contDiffOn.congr fun u hu => theta_eq geometry hu hx hy

/-! ### The one-variable vertex lower bound -/

/-- If `g` is twice differentiable on `[a, b]` with `|g''| ≤ L`, then every value of `g` on
`[a, b]` is at least `min (g a) (g b) - L (b - a) ^ 2 / 8`. -/
private theorem vertex_lower_bound {g : ℝ → ℝ} {a b L : ℝ} (hab : a ≤ b)
    (hg : ContDiffOn ℝ 2 g (Set.Icc a b))
    (hL : ∀ x ∈ Set.Icc a b, |deriv (deriv g) x| ≤ L) :
    ∀ x ∈ Set.Icc a b, min (g a) (g b) - L * (b - a) ^ 2 / 8 ≤ g x := by
  intro x hx
  obtain ⟨xs, hxs, hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨a, Set.left_mem_Icc.mpr hab⟩ hg.continuousOn
  have hL0 : 0 ≤ L := le_trans (abs_nonneg _) (hL xs hxs)
  have hgx : g xs ≤ g x := hmin hx
  have key : min (g a) (g b) - L * (b - a) ^ 2 / 8 ≤ g xs := by
    rcases eq_or_lt_of_le hxs.1 with hxa | ha
    · rw [hxa.symm]
      have hmin_le : min (g a) (g b) ≤ g a := min_le_left _ _
      have hsq : 0 ≤ L * (b - a) ^ 2 / 8 := by positivity
      linarith
    · rcases eq_or_lt_of_le hxs.2 with hxb | hb
      · rw [hxb]
        have hmin_le : min (g a) (g b) ≤ g b := min_le_right _ _
        have hsq : 0 ≤ L * (b - a) ^ 2 / 8 := by positivity
        linarith
      · have hloc : IsLocalMin g xs := hmin.isLocalMin (Icc_mem_nhds ha hb)
        have hd0 : deriv g xs = 0 := hloc.deriv_eq_zero
        have hcd : ContDiffAt ℝ 2 g xs := hg.contDiffAt (Icc_mem_nhds ha hb)
        have hstep : ∀ e : ℝ, xs ≠ e → e ∈ Set.Icc a b →
            g e ≤ g xs + L * (e - xs) ^ 2 / 2 := by
          intro e hne he
          have hsub : Set.uIcc xs e ⊆ Set.Icc a b := by
            intro t ht
            exact ⟨le_trans (le_min hxs.1 he.1) ht.1, le_trans ht.2 (max_le hxs.2 he.2)⟩
          obtain ⟨x', hx', heq⟩ :=
            taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) (x := e) (x₀ := xs) hne
              (hg.mono hsub)
          have htl : taylorWithinEval g 1 (Set.uIcc xs e) xs e =
              g xs + derivWithin g (Set.uIcc xs e) xs * (e - xs) := by
            rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
            simp only [iteratedDerivWithin_zero, iteratedDerivWithin_one, Nat.factorial_zero,
              Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one, one_mul, smul_eq_mul]
            ring
          have hdw : derivWithin g (Set.uIcc xs e) xs = 0 := by
            have h1 := (hcd.differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt.derivWithin
              (uniqueDiffOn_uIcc hne xs Set.left_mem_uIcc)
            rw [h1, hd0]
          have hmem : x' ∈ Set.Icc a b := hsub ⟨hx'.1.le, hx'.2.le⟩
          have hd2 : iteratedDeriv (1 + 1) g x' = deriv (deriv g) x' := by
            rw [iteratedDeriv_succ, iteratedDeriv_one]
          have hfact : (Nat.factorial (1 + 1) : ℝ) = 2 := by norm_num
          have hpow : (e - xs) ^ (1 + 1) = (e - xs) ^ 2 := by ring
          rw [htl, hdw, zero_mul, add_zero, hd2, hfact, hpow] at heq
          have hmul : deriv (deriv g) x' * (e - xs) ^ 2 ≤ L * (e - xs) ^ 2 :=
            mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hL x' hmem)) (sq_nonneg _)
          linarith
        by_cases hnear : xs - a ≤ b - xs
        · have h1 := hstep a (ne_of_gt ha) ⟨le_rfl, hab⟩
          have hsq : (a - xs) ^ 2 = (xs - a) ^ 2 := by ring
          have h1' : g a ≤ g xs + L * (xs - a) ^ 2 / 2 := by linarith
          have h2 : (xs - a) ^ 2 ≤ ((b - a) / 2) ^ 2 :=
            pow_le_pow_left₀ (le_of_lt (sub_pos.mpr ha)) (by linarith) 2
          have h3 : L * (xs - a) ^ 2 / 2 ≤ L * ((b - a) / 2) ^ 2 / 2 := by
            have := mul_le_mul_of_nonneg_left h2 hL0
            linarith
          have h4 : L * ((b - a) / 2) ^ 2 / 2 = L * (b - a) ^ 2 / 8 := by ring
          have hmin_le : min (g a) (g b) ≤ g a := min_le_left _ _
          linarith
        · have h1 := hstep b (ne_of_lt hb) ⟨hab, le_rfl⟩
          have h2 : (b - xs) ^ 2 ≤ ((b - a) / 2) ^ 2 :=
            pow_le_pow_left₀ (le_of_lt (sub_pos.mpr hb)) (by linarith) 2
          have h3 : L * (b - xs) ^ 2 / 2 ≤ L * ((b - a) / 2) ^ 2 / 2 := by
            have := mul_le_mul_of_nonneg_left h2 hL0
            linarith
          have h4 : L * ((b - a) / 2) ^ 2 / 2 = L * (b - a) ^ 2 / 8 := by ring
          have hmin_le : min (g a) (g b) ≤ g b := min_le_right _ _
          linarith
  linarith

/-! ### Choosing the vertex from a minimum of two values -/

private theorem vertex_of_min {f : ℝ → ℝ} {a b c Z : ℝ} (h : min (f a) (f b) - c ≤ Z) :
    ∃ v ∈ ({a, b} : Set ℝ), f v - c ≤ Z := by
  rcases min_cases (f a) (f b) with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact ⟨a, by simp, by linarith⟩
  · exact ⟨b, by simp, by linarith⟩

/-! ### The vertex remainder -/

private theorem vertex_remainder (geometry : G4_1) (h3 : G4_3) (h8 : G4_8) :
    vertexRemainder := by
  intro s₀ s₁ x₀ y₀ side hs₀ hs₁ hsle hside hx₀ hx₁ hy₀ hy₁ s hs x hx y hy
  have hs_pos : 0 < s := lt_of_lt_of_le (by norm_num) (le_trans hs₀.1 hs.1)
  have hs_mem : s ∈ Set.Icc (13 : ℝ) 16 := ⟨le_trans hs₀.1 hs.1, le_trans hs.2 hs₁.2⟩
  have hx0_pos : 0 < x₀ := lt_of_lt_of_le (by norm_num) hx₀.1
  have hy0_pos : 0 < y₀ := lt_of_lt_of_le (by norm_num) hy₀.1
  have hy_mem : y ∈ broadInterval := ⟨le_trans hy₀.1 hy.1, le_trans hy.2 hy₁.2⟩
  have hxmem : ∀ u ∈ Set.Icc x₀ (x₀ + side), u ∈ broadInterval := fun u hu =>
    ⟨le_trans hx₀.1 hu.1, le_trans hu.2 hx₁.2⟩
  have hymem : ∀ u ∈ Set.Icc y₀ (y₀ + side), u ∈ broadInterval := fun u hu =>
    ⟨le_trans hy₀.1 hu.1, le_trans hu.2 hy₁.2⟩
  -- the `x` direction
  have hX : min (theta s x₀ y) (theta s (x₀ + side) y) - 4 * side ^ 2 / 8 ≤ theta s x y := by
    have h := vertex_lower_bound (g := fun u => theta s u y) (a := x₀) (b := x₀ + side) (L := 4)
      (by linarith)
      ((contDiffOn_theta_x geometry hs_pos (lt_of_lt_of_le (by norm_num) hy_mem.1)).mono
        fun u hu => lt_of_lt_of_le hx0_pos hu.1)
      (fun u hu => (h3 s hs_mem u (hxmem u hu) y hy_mem).2.2.2.1)
    have h' := h x hx
    have heq : 4 * (x₀ + side - x₀) ^ 2 / 8 = 4 * side ^ 2 / 8 := by ring
    linarith
  obtain ⟨xv, hxv_mem, hxv_le⟩ :=
    vertex_of_min (f := fun u => theta s u y) (a := x₀) (b := x₀ + side) hX
  have hxv_broad : xv ∈ broadInterval := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxv_mem
    rcases hxv_mem with h | h
    · rw [h]; exact hx₀
    · rw [h]; exact hx₁
  have hxv_pos : 0 < xv := lt_of_lt_of_le (by norm_num) hxv_broad.1
  -- the `y` direction
  have hY : min (theta s xv y₀) (theta s xv (y₀ + side)) - 4 * side ^ 2 / 8 ≤
      theta s xv y := by
    have h := vertex_lower_bound (g := fun u => theta s xv u) (a := y₀) (b := y₀ + side) (L := 4)
      (by linarith)
      ((contDiffOn_theta_y geometry hs_pos hxv_pos).mono
        fun u hu => lt_of_lt_of_le hy0_pos hu.1)
      (fun u hu => (h3 s hs_mem xv hxv_broad u (hymem u hu)).2.2.2.2)
    have h' := h y hy
    have heq : 4 * (y₀ + side - y₀) ^ 2 / 8 = 4 * side ^ 2 / 8 := by ring
    linarith
  obtain ⟨yv, hyv_mem, hyv_le⟩ :=
    vertex_of_min (f := fun u => theta s xv u) (a := y₀) (b := y₀ + side) hY
  have hyv_broad : yv ∈ broadInterval := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hyv_mem
    rcases hyv_mem with h | h
    · rw [h]; exact hy₀
    · rw [h]; exact hy₁
  have hyv_pos : 0 < yv := lt_of_lt_of_le (by norm_num) hyv_broad.1
  -- the `s` direction
  have hS : min (theta s₀ xv yv) (theta s₁ xv yv) - (1 / 64 : ℝ) * (s₁ - s₀) ^ 2 / 8 ≤
      theta s xv yv := by
    have h := vertex_lower_bound (g := fun u => theta u xv yv) (a := s₀) (b := s₁)
      (L := 1 / 64) hsle
      ((contDiffOn_theta_s geometry hxv_pos hyv_pos).mono
        fun u hu => lt_of_lt_of_le (by norm_num) (le_trans hs₀.1 hu.1))
      (fun u hu => h8 u ⟨le_trans hs₀.1 hu.1, le_trans hu.2 hs₁.2⟩ xv hxv_broad yv hyv_broad)
    have h' := h s hs
    linarith
  obtain ⟨sv, hsv_mem, hsv_le⟩ :=
    vertex_of_min (f := fun u => theta u xv yv) (a := s₀) (b := s₁) hS
  refine ⟨sv, hsv_mem, xv, ?_, yv, ?_, ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxv_mem
    rcases hxv_mem with h | h
    · rw [h]; simp
    · rw [h]; simp
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hyv_mem
    rcases hyv_mem with h | h
    · rw [h]; simp
    · rw [h]; simp
  · have hside_eq : 4 * side ^ 2 / 8 + 4 * side ^ 2 / 8 = side ^ 2 := by ring
    have hsq_eq : (1 / 64 : ℝ) * (s₁ - s₀) ^ 2 / 8 = (s₁ - s₀) ^ 2 / 512 := by ring
    linarith

/-! ### The strict vertex-margin rule -/

private theorem box_positive (geometry : G4_1) (h3 : G4_3) (h8 : G4_8)
    (B : ClosedBox) (hadm : B.Admissible) (hmargin : B.VertexMargin)
    (s x y : ℝ) (hcont : B.Contains s x y) : 0 < theta s x y := by
  obtain ⟨hsL, hsU, hsle, hside, hxL, hxU, hyL, hyU⟩ := hadm
  obtain ⟨hs, hx, hy⟩ := hcont
  obtain ⟨sv, hsv, xv, hxv, yv, hyv, hle⟩ :=
    vertex_remainder geometry h3 h8 B.sLower B.sUpper B.xLower B.yLower B.side
      hsL hsU hsle hside hxL hxU hyL hyU s hs x hx y hy
  have hm := hmargin sv hsv xv hxv yv hyv
  linarith

/-! ### The two closed covering rules -/

private theorem box_bisectCovers (B : ClosedBox) (s x y : ℝ) (h : B.Contains s x y) :
    ∃ upper : Bool, (B.bisectExponent upper).Contains s x y := by
  obtain ⟨hs, hx, hy⟩ := h
  by_cases hmid : s ≤ (B.sLower + B.sUpper) / 2
  · refine ⟨false, ?_⟩
    dsimp only [ClosedBox.bisectExponent, ClosedBox.Contains]
    simp only [Bool.false_eq_true, ite_false]
    exact ⟨⟨hs.1, hmid⟩, hx, hy⟩
  · refine ⟨true, ?_⟩
    dsimp only [ClosedBox.bisectExponent, ClosedBox.Contains]
    simp only [eq_self, ite_true]
    exact ⟨⟨by linarith, hs.2⟩, hx, hy⟩

private theorem box_quarterCovers (B : ClosedBox) (s x y : ℝ) (h : B.Contains s x y) :
    ∃ right top : Bool, (B.quarterSquare right top).Contains s x y := by
  obtain ⟨hs, hx, hy⟩ := h
  by_cases hxr : B.xLower + B.side / 2 ≤ x
  · by_cases hyt : B.yLower + B.side / 2 ≤ y
    · refine ⟨true, true, ?_⟩
      dsimp only [ClosedBox.quarterSquare, ClosedBox.Contains]
      simp only [eq_self, ite_true]
      exact ⟨hs, ⟨by linarith [hx.1, hx.2, hxr], by linarith [hx.1, hx.2, hxr]⟩,
        ⟨by linarith [hy.1, hy.2, hyt], by linarith [hy.1, hy.2, hyt]⟩⟩
    · refine ⟨true, false, ?_⟩
      dsimp only [ClosedBox.quarterSquare, ClosedBox.Contains]
      simp only [eq_self, Bool.false_eq_true, ite_true, ite_false]
      exact ⟨hs, ⟨by linarith [hx.1, hx.2, hxr], by linarith [hx.1, hx.2, hxr]⟩,
        ⟨by linarith [hy.1, hy.2, hyt], by linarith [hy.1, hy.2, hyt]⟩⟩
  · by_cases hyt : B.yLower + B.side / 2 ≤ y
    · refine ⟨false, true, ?_⟩
      dsimp only [ClosedBox.quarterSquare, ClosedBox.Contains]
      simp only [eq_self, Bool.false_eq_true, ite_true, ite_false]
      exact ⟨hs, ⟨by linarith [hx.1, hx.2, hxr], by linarith [hx.1, hx.2, hxr]⟩,
        ⟨by linarith [hy.1, hy.2, hyt], by linarith [hy.1, hy.2, hyt]⟩⟩
    · refine ⟨false, false, ?_⟩
      dsimp only [ClosedBox.quarterSquare, ClosedBox.Contains]
      simp only [Bool.false_eq_true, ite_false]
      exact ⟨hs, ⟨by linarith [hx.1, hx.2, hxr], by linarith [hx.1, hx.2, hxr]⟩,
        ⟨by linarith [hy.1, hy.2, hyt], by linarith [hy.1, hy.2, hyt]⟩⟩

/-! ### The delivery -/

public theorem proof : Statement := by
  intro geometry h3 h8
  exact ⟨vertex_remainder geometry h3 h8,
    fun B hadm hmargin s x y hcont => box_positive geometry h3 h8 B hadm hmargin s x y hcont,
    box_bisectCovers, box_quarterCovers⟩

end FivePointEnergy.Tasks.G4.Task_G4_4.BoxSoundness
