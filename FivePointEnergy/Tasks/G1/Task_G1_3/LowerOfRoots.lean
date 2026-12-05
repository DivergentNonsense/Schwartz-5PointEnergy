module

public import FivePointEnergy.TaskStatements.G1
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # G1-3: the common lower bound from four simple roots (Schwartz v4, §4.8)

The `lowerOfRoots` field of `TaskStatements.G1.G1_3`: if `P` satisfies the five matching
conditions and `ψ_s(P) = sP − 2(4 − t)P'` has exactly the simple roots `u, 1, v, 2` in `[0, 4]`,
then `P(4 − r²) ≤ r^{-s}` for `0 < r ≤ 2`.

* In the variable `t = 4 − r²` consider `g(t) = P(t)(4 − t)^{s/2}`. Then
  `g' = −½(4 − t)^{s/2 − 1} ψ_s`, the matching values give `g(0) = g(1) = g(2) = 1`, and
  `g(4) = 0`.
* Between consecutive roots `ψ_s` keeps its sign (intermediate value theorem). At a simple root
  the sign changes, since otherwise the root is a local extremum with vanishing derivative.
* On `(2, 4)` the sign is positive: otherwise `g` increases from `g(2) = 1` to `g(4) = 0`.
  Hence `g` decreases on `[0, u]`, increases on `[u, 1]`, decreases on `[1, v]`, increases on
  `[v, 2]` and decreases on `[2, 4]`, so `g ≤ 1` on `[0, 4]`.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace FivePointEnergy.Tasks.G1.Task_G1_3.LowerOfRoots

open FivePointEnergy.TaskStatements.G1

/-! ### The ratio to the Riesz potential -/

/-- The ratio of the interpolant to the Riesz potential, in the variable `t = 4 − r²`. -/
def ratio (s : ℝ) (P : Polynomial ℝ) (t : ℝ) : ℝ := P.eval t * (4 - t) ^ (s / 2)

theorem psi_eval (s : ℝ) (P : Polynomial ℝ) (t : ℝ) :
    (psi s P).eval t = s * P.eval t - 2 * (4 - t) * P.derivative.eval t := by
  simp [psi]

theorem continuous_ratio {s : ℝ} (hs : 0 < s) (P : Polynomial ℝ) : Continuous (ratio s P) :=
  (Polynomial.continuous P).mul
    ((continuous_const.sub continuous_id).rpow_const fun _ => Or.inr (by positivity))

theorem hasDerivAt_ratio (s : ℝ) (P : Polynomial ℝ) {t : ℝ} (ht : t < 4) :
    HasDerivAt (ratio s P) (-(1 / 2) * (4 - t) ^ (s / 2 - 1) * (psi s P).eval t) t := by
  have h4 : 0 < 4 - t := by linarith
  have h1 : HasDerivAt (fun x : ℝ => 4 - x) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 4
  have hpow := h1.rpow_const (p := s / 2) (Or.inl h4.ne')
  have hprod : HasDerivAt (ratio s P) (P.derivative.eval t * (4 - t) ^ (s / 2) +
      P.eval t * (-1 * (s / 2) * (4 - t) ^ (s / 2 - 1))) t :=
    (Polynomial.hasDerivAt P t).mul hpow
  convert hprod using 1
  rw [psi_eval, Real.rpow_sub_one h4.ne']
  field_simp
  ring

theorem ratio_of_eval {s : ℝ} {P : Polynomial ℝ} {t c : ℝ} (hc : 0 < c) (ht : 4 - t = c)
    (hP : P.eval t = c ^ (-s / 2)) : ratio s P t = 1 := by
  unfold ratio
  rw [hP, ht, ← Real.rpow_add hc, show -s / 2 + s / 2 = (0 : ℝ) by ring, Real.rpow_zero]

theorem ratio_four {s : ℝ} (hs : 0 < s) (P : Polynomial ℝ) : ratio s P 4 = 0 := by
  unfold ratio
  rw [sub_self, Real.zero_rpow (by positivity), mul_zero]

/-! ### Monotonicity from the sign of `ψ_s` -/

theorem ratio_antitoneOn {s : ℝ} (hs : 0 < s) {P : Polynomial ℝ} {a b : ℝ} (hb : b ≤ 4)
    (hpos : ∀ x ∈ Set.Ioo a b, 0 < (psi s P).eval x) : AntitoneOn (ratio s P) (Set.Icc a b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) (continuous_ratio hs P).continuousOn ?_ ?_
  · rw [interior_Icc]
    exact fun x hx => (hasDerivAt_ratio s P (hx.2.trans_le hb)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    rw [(hasDerivAt_ratio s P (hx.2.trans_le hb)).deriv]
    have hp : 0 < (4 - x) ^ (s / 2 - 1) := Real.rpow_pos_of_pos (by linarith [hx.2]) _
    nlinarith [hpos x hx]

theorem ratio_monotoneOn {s : ℝ} (hs : 0 < s) {P : Polynomial ℝ} {a b : ℝ} (hb : b ≤ 4)
    (hneg : ∀ x ∈ Set.Ioo a b, (psi s P).eval x < 0) : MonotoneOn (ratio s P) (Set.Icc a b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) (continuous_ratio hs P).continuousOn ?_ ?_
  · rw [interior_Icc]
    exact fun x hx => (hasDerivAt_ratio s P (hx.2.trans_le hb)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    rw [(hasDerivAt_ratio s P (hx.2.trans_le hb)).deriv]
    have hp : 0 < (4 - x) ^ (s / 2 - 1) := Real.rpow_pos_of_pos (by linarith [hx.2]) _
    nlinarith [hneg x hx]

/-! ### Signs of a polynomial between and across simple roots -/

theorem pos_on_of_pos {f : Polynomial ℝ} {a b : ℝ} (hne : ∀ x ∈ Set.Ioo a b, f.eval x ≠ 0)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a b) (h : 0 < f.eval x₀) : ∀ x ∈ Set.Ioo a b, 0 < f.eval x := by
  intro x hx
  by_contra hle
  have hfx : f.eval x < 0 := lt_of_le_of_ne (not_lt.mp hle) (hne x hx)
  have hmem : (0 : ℝ) ∈ Set.uIcc (f.eval x₀) (f.eval x) :=
    Set.mem_uIcc.mpr (Or.inr ⟨hfx.le, h.le⟩)
  obtain ⟨z, hz, hfz⟩ := intermediate_value_uIcc (Polynomial.continuous f).continuousOn hmem
  exact hne z (Set.ordConnected_Ioo.uIcc_subset hx₀ hx hz) hfz

theorem neg_on_of_neg {f : Polynomial ℝ} {a b : ℝ} (hne : ∀ x ∈ Set.Ioo a b, f.eval x ≠ 0)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a b) (h : f.eval x₀ < 0) : ∀ x ∈ Set.Ioo a b, f.eval x < 0 := by
  have hne' : ∀ x ∈ Set.Ioo a b, (-f).eval x ≠ 0 := fun x hx => by simpa using hne x hx
  intro x hx
  have := pos_on_of_pos hne' hx₀ (by simpa using h) x hx
  simpa using this

/-- At a simple root the sign changes: equal signs on both sides make it a local extremum. -/
theorem not_same_sign {f : Polynomial ℝ} {a z b : ℝ} (haz : a < z) (hzb : z < b)
    (hz : f.eval z = 0) (hd : f.derivative.eval z ≠ 0) :
    ¬ ((∀ x ∈ Set.Ioo a z, 0 < f.eval x) ∧ ∀ x ∈ Set.Ioo z b, 0 < f.eval x) ∧
      ¬ ((∀ x ∈ Set.Ioo a z, f.eval x < 0) ∧ ∀ x ∈ Set.Ioo z b, f.eval x < 0) := by
  constructor
  · rintro ⟨hl, hr⟩
    have hmin : IsLocalMin (fun x => f.eval x) z := by
      filter_upwards [Ioo_mem_nhds haz hzb] with x hx
      rcases lt_trichotomy x z with h | rfl | h
      · rw [hz]
        exact (hl x ⟨hx.1, h⟩).le
      · exact le_rfl
      · rw [hz]
        exact (hr x ⟨h, hx.2⟩).le
    exact hd (hmin.hasDerivAt_eq_zero (Polynomial.hasDerivAt f z))
  · rintro ⟨hl, hr⟩
    have hmax : IsLocalMax (fun x => f.eval x) z := by
      filter_upwards [Ioo_mem_nhds haz hzb] with x hx
      rcases lt_trichotomy x z with h | rfl | h
      · rw [hz]
        exact (hl x ⟨hx.1, h⟩).le
      · exact le_rfl
      · rw [hz]
        exact (hr x ⟨h, hx.2⟩).le
    exact hd (hmax.hasDerivAt_eq_zero (Polynomial.hasDerivAt f z))

theorem neg_left_of_pos_right {f : Polynomial ℝ} {a z b : ℝ} (haz : a < z) (hzb : z < b)
    (hz : f.eval z = 0) (hd : f.derivative.eval z ≠ 0) (hne : ∀ x ∈ Set.Ioo a z, f.eval x ≠ 0)
    (hr : ∀ x ∈ Set.Ioo z b, 0 < f.eval x) : ∀ x ∈ Set.Ioo a z, f.eval x < 0 := by
  have hm : (a + z) / 2 ∈ Set.Ioo a z := ⟨by linarith, by linarith⟩
  rcases lt_or_gt_of_ne (hne _ hm) with h | h
  · exact neg_on_of_neg hne hm h
  · exact absurd ⟨pos_on_of_pos hne hm h, hr⟩ (not_same_sign haz hzb hz hd).1

theorem pos_left_of_neg_right {f : Polynomial ℝ} {a z b : ℝ} (haz : a < z) (hzb : z < b)
    (hz : f.eval z = 0) (hd : f.derivative.eval z ≠ 0) (hne : ∀ x ∈ Set.Ioo a z, f.eval x ≠ 0)
    (hr : ∀ x ∈ Set.Ioo z b, f.eval x < 0) : ∀ x ∈ Set.Ioo a z, 0 < f.eval x := by
  have hm : (a + z) / 2 ∈ Set.Ioo a z := ⟨by linarith, by linarith⟩
  rcases lt_or_gt_of_ne (hne _ hm) with h | h
  · exact absurd ⟨neg_on_of_neg hne hm h, hr⟩ (not_same_sign haz hzb hz hd).2
  · exact pos_on_of_pos hne hm h

/-! ### The lower bound -/

/-- The `lowerOfRoots` field of `G1_3`. -/
theorem lowerOfRoots : ∀ (s : ℝ) (P : Polynomial ℝ), 0 < s → Matching 1 s P →
    FourSimpleRoots (psi s P) → PointwiseLower s P := by
  intro s P hs hm hroots
  obtain ⟨u, ⟨hu0, hu1⟩, v, ⟨hv1, hv2⟩, hiff, hsimple⟩ := hroots
  -- The matching values make the ratio equal to one at `t = 0, 1, 2`.
  have m0 := hm 0
  have m1 := hm 1
  have m2 := hm 2
  simp only [matchingValue, rhs, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at m0 m1 m2
  have g0 : ratio s P 0 = 1 := ratio_of_eval (by norm_num) (by norm_num) m2
  have g1 : ratio s P 1 = 1 := ratio_of_eval (by norm_num) (by norm_num) m1
  have g2 : ratio s P 2 = 1 := ratio_of_eval (by norm_num) (by norm_num) m0
  have g4 : ratio s P 4 = 0 := ratio_four hs P
  -- Roots, simple roots and the zero-free intervals of `ψ_s`.
  have root : ∀ z ∈ Set.Icc (0 : ℝ) 4, (z = u ∨ z = 1 ∨ z = v ∨ z = 2) →
      (psi s P).eval z = 0 := fun z hz h => (hiff z hz).mpr h
  have ru : (psi s P).eval u = 0 := root u ⟨by linarith, by linarith⟩ (by simp)
  have r1 : (psi s P).eval 1 = 0 := root 1 ⟨by norm_num, by norm_num⟩ (by simp)
  have rv : (psi s P).eval v = 0 := root v ⟨by linarith, by linarith⟩ (by simp)
  have r2 : (psi s P).eval 2 = 0 := root 2 ⟨by norm_num, by norm_num⟩ (by simp)
  have du : (psi s P).derivative.eval u ≠ 0 := hsimple u (by simp)
  have d1 : (psi s P).derivative.eval 1 ≠ 0 := hsimple 1 (by simp)
  have dv : (psi s P).derivative.eval v ≠ 0 := hsimple v (by simp)
  have d2 : (psi s P).derivative.eval 2 ≠ 0 := hsimple 2 (by simp)
  have nz : ∀ a b : ℝ, 0 ≤ a → b ≤ 4 →
      (∀ x ∈ Set.Ioo a b, x ≠ u ∧ x ≠ 1 ∧ x ≠ v ∧ x ≠ 2) →
      ∀ x ∈ Set.Ioo a b, (psi s P).eval x ≠ 0 := by
    intro a b ha hb havoid x hx hzero
    obtain ⟨h1, h2, h3, h4⟩ := havoid x hx
    rcases (hiff x ⟨by linarith [hx.1], by linarith [hx.2]⟩).mp hzero with h | h | h | h <;>
      contradiction
  have nz5 := nz 2 4 (by norm_num) le_rfl fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.1], by linarith [hx.1], by linarith [hx.1]⟩
  have nz4 := nz v 2 (by linarith) (by norm_num) fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.1], by linarith [hx.1], by linarith [hx.2]⟩
  have nz3 := nz 1 v (by norm_num) (by linarith) fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.1], by linarith [hx.2], by linarith [hx.2]⟩
  have nz2 := nz u 1 (by linarith) (by norm_num) fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2], by linarith [hx.2], by linarith [hx.2]⟩
  have nz1 := nz 0 u le_rfl (by linarith) fun x hx =>
    ⟨by linarith [hx.2], by linarith [hx.2], by linarith [hx.2], by linarith [hx.2]⟩
  -- On `(2, 4)` the sign is positive, since `g(4) = 0 < 1 = g(2)`.
  have pos5 : ∀ x ∈ Set.Ioo (2 : ℝ) 4, 0 < (psi s P).eval x := by
    have h3 : (3 : ℝ) ∈ Set.Ioo (2 : ℝ) 4 := ⟨by norm_num, by norm_num⟩
    rcases lt_or_gt_of_ne (nz5 3 h3) with h | h
    · have hmono := ratio_monotoneOn hs (le_refl (4 : ℝ)) (neg_on_of_neg nz5 h3 h)
      have := hmono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (2 : ℝ) ≤ 4)
      rw [g2, g4] at this
      norm_num at this
    · exact pos_on_of_pos nz5 h3 h
  -- The sign alternates across the simple roots `2, v, 1, u`.
  have neg4 := neg_left_of_pos_right hv2 (by norm_num : (2 : ℝ) < 4) r2 d2 nz4 pos5
  have pos3 := pos_left_of_neg_right hv1 hv2 rv dv nz3 neg4
  have neg2 := neg_left_of_pos_right hu1 hv1 r1 d1 nz2 pos3
  have pos1 := pos_left_of_neg_right hu0 hu1 ru du nz1 neg2
  -- Hence `g ≤ 1` on `[0, 4]`.
  have gle : ∀ t ∈ Set.Icc (0 : ℝ) 4, ratio s P t ≤ 1 := by
    intro t ⟨ht0, ht4⟩
    rcases le_total t u with htu | htu
    · have h := ratio_antitoneOn hs (by linarith) pos1 ⟨le_rfl, hu0.le⟩ ⟨ht0, htu⟩ ht0
      rwa [g0] at h
    rcases le_total t 1 with ht1 | ht1
    · have h := ratio_monotoneOn hs (by norm_num) neg2 ⟨htu, ht1⟩ ⟨hu1.le, le_rfl⟩ ht1
      rwa [g1] at h
    rcases le_total t v with htv | htv
    · have h := ratio_antitoneOn hs (by linarith) pos3 ⟨le_rfl, hv1.le⟩ ⟨ht1, htv⟩ ht1
      rwa [g1] at h
    rcases le_total t 2 with ht2 | ht2
    · have h := ratio_monotoneOn hs (by norm_num) neg4 ⟨htv, ht2⟩ ⟨hv2.le, le_rfl⟩ ht2
      rwa [g2] at h
    · have h := ratio_antitoneOn hs le_rfl pos5 ⟨le_rfl, by norm_num⟩ ⟨ht2, ht4⟩ ht2
      rwa [g2] at h
  -- Back in the chord variable: `P(4 − r²) (r²)^{s/2} ≤ 1`.
  intro r ⟨hr0, hr2⟩
  have hr2' : 0 < r ^ 2 := by positivity
  have ht : 4 - r ^ 2 ∈ Set.Icc (0 : ℝ) 4 := ⟨by nlinarith, by nlinarith⟩
  have h := gle _ ht
  unfold ratio at h
  rw [sub_sub_cancel] at h
  have hpow : 0 < (r ^ 2) ^ (s / 2) := Real.rpow_pos_of_pos hr2' _
  rw [riesz, ite_eq_left hs, show -s / 2 = -(s / 2) by ring, Real.rpow_neg hr2'.le, ← one_div,
    le_div_iff₀ hpow]
  exact h

end FivePointEnergy.Tasks.G1.Task_G1_3.LowerOfRoots
