module

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Descartes' rule for exponential sums

Schwartz, *Divide and Conquer*, arXiv:2301.05090v4, Lemma 2.5.
An alternating sequence of strict signs at finitely many increasing samples
has at most as many transitions as the coefficient list.
-/

open Filter Polynomial Set
open scoped BigOperators Topology

namespace FivePointEnergy

private theorem coeffList_filter_monomials {n : ℕ} (c : Fin n → ℝ) (d : Fin n → ℕ)
    (hc : ∀ i, c i ≠ 0) (hd : StrictAnti d) :
    (∑ i, monomial (d i) (c i)).coeffList.filter (fun a => !decide (a = 0)) =
      List.ofFn c := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    let p : ℝ[X] := monomial (d 0) (c 0)
    let q : ℝ[X] := ∑ i : Fin n, monomial (d i.succ) (c i.succ)
    have hp : p.degree = (d 0 : WithBot ℕ) := degree_monomial (d 0) (hc 0)
    have hq : q.degree < p.degree := by
      rw [hp, degree_lt_iff_coeff_zero]
      intro k hk
      rw [show q = _ from rfl, finsetSum_coeff]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hid : d i.succ < d 0 := hd (Fin.succ_pos i)
      exact coeff_monomial_of_ne _ (hid.trans_le hk).ne.symm
    have hpq : p + q ≠ 0 := by
      rw [← leadingCoeff_ne_zero, leadingCoeff_add_of_degree_lt' hq]
      simpa [p] using hc 0
    have htail := ih (fun i => c i.succ) (fun i => d i.succ)
      (fun i => hc i.succ) (fun _ _ hij => hd (Fin.succ_lt_succ_iff.mpr hij))
    rw [Fin.sum_univ_succ]
    change (p + q).coeffList.filter _ = _
    rw [coeffList_eraseLead hpq, leadingCoeff_add_of_degree_lt' hq,
      leadingCoeff_monomial, eraseLead_add_of_degree_lt_left hq, List.ofFn_succ]
    simp [hc 0, htail, p, q]

private theorem polynomial_signVariations_of_monomials {n : ℕ} (c : Fin n → ℝ) (d : Fin n → ℕ)
    (hc : ∀ i, c i ≠ 0) (hd : StrictAnti d) :
    (∑ i, monomial (d i) (c i)).signVariations = (List.ofFn c).signVariations := by
  classical
  rw [Polynomial.signVariations, ← List.signVariations_filter_ne_zero,
    coeffList_filter_monomials c d hc hd]

private theorem le_signVariations_of_alternating_eval (p : ℝ[X]) (hp : p ≠ 0)
    {m : ℕ} (x : Fin (m + 1) → ℝ) (hx : StrictAnti x) (hpos : ∀ i, 0 < x i)
    (hs : ∀ i : Fin m, p.eval (x i.castSucc) * p.eval (x i.succ) < 0) :
    m ≤ p.signVariations := by
  classical
  have hbetween (i : Fin m) :
      ∃ y ∈ Ioo (x i.succ) (x i.castSucc), p.eval y = 0 := by
    have hlt := hx i.castSucc_lt_succ
    have hs' := hs i
    have hzero : (0 : ℝ) ∈ uIcc (p.eval (x i.succ)) (p.eval (x i.castSucc)) := by
      rcases mul_neg_iff.mp hs' with h | h
      · rw [uIcc_of_le (h.2.trans h.1).le]
        exact ⟨h.2.le, h.1.le⟩
      · rw [uIcc_comm, uIcc_of_le (h.1.trans h.2).le]
        exact ⟨h.1.le, h.2.le⟩
    obtain ⟨y, hy, hey⟩ := intermediate_value_uIcc p.continuousOn hzero
    rw [uIcc_of_le hlt.le] at hy
    refine ⟨y, ⟨hy.1.lt_of_ne ?_, hy.2.lt_of_ne ?_⟩, hey⟩
    · rintro rfl
      simp [hey] at hs'
    · rintro rfl
      simp [hey] at hs'
  choose y hy hroot using hbetween
  have hyanti : StrictAnti y := by
    intro i j hij
    have hij' : i.succ ≤ j.castSucc := by
      exact Nat.succ_le_of_lt hij
    exact (hy j).2.trans ((hx.antitone hij').trans_lt (hy i).1)
  let S := Finset.univ.map ⟨y, hyanti.injective⟩
  have hS : S ⊆ (p.roots.filter (0 < ·)).toFinset := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
    exact Multiset.mem_toFinset.mpr <|
      Multiset.mem_filter.mpr ⟨(mem_roots hp).mpr (hroot i), (hpos i.succ).trans (hy i).1⟩
  calc
    m = S.card := by simp [S]
    _ ≤ ((p.roots.filter (0 < ·)).toFinset).card := Finset.card_mono hS
    _ ≤ (p.roots.filter (0 < ·)).card := Multiset.toFinset_card_le _
    _ = p.roots.countP (0 < ·) := (Multiset.countP_eq_card_filter _ _).symm
    _ ≤ p.signVariations := p.roots_countP_pos_le_signVariations


/-- The index offset keeps the integer exponents distinct even when two rates coincide.
After division by `n * D`, its contribution tends to zero. -/
private noncomputable def gridExponent {n : ℕ} (a : Fin n → ℝ) (D : ℝ) (i : Fin n) : ℕ :=
  n * ⌊a i * D⌋₊ + (n - i.val)

private theorem gridExponent_strictAnti {n : ℕ} {a : Fin n → ℝ} (ha : Antitone a)
    {D : ℝ} (hD : 0 ≤ D) : StrictAnti (gridExponent a D) := by
  intro i j hij
  have hfloor : ⌊a j * D⌋₊ ≤ ⌊a i * D⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (ha hij.le) hD)
  have hindex : n - j.val < n - i.val := by omega
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left n hfloor) hindex

private theorem tendsto_gridExponent {n : ℕ} {a : Fin n → ℝ} (i : Fin n) (ha : 0 ≤ a i) :
    Tendsto (fun D : ℝ => (gridExponent a D i : ℝ) / ((n : ℝ) * D)) atTop (𝓝 (a i)) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  have hmain := tendsto_nat_floor_mul_div_atTop ha
  have herr : Tendsto (fun D : ℝ => ((n - i.val : ℕ) : ℝ) / (n : ℝ) * D⁻¹)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (((n - i.val : ℕ) : ℝ) / n)
  have hsum : Tendsto (fun D : ℝ =>
      (⌊a i * D⌋₊ : ℝ) / D + ((n - i.val : ℕ) : ℝ) / (n : ℝ) * D⁻¹)
      atTop (𝓝 (a i)) := by simpa only [add_zero] using hmain.add herr
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hD
  simp only [gridExponent, Nat.cast_add, Nat.cast_mul]
  field_simp [hn, hD.ne']

private theorem signVariations_of_alternating_exp_sum {n m : ℕ} (hn : 0 < n)
    (a c : Fin n → ℝ) (ha : Antitone a) (hnonneg : ∀ i, 0 ≤ a i)
    (hc : ∀ i, c i ≠ 0) (s : Fin (m + 1) → ℝ) (hs : StrictMono s)
    (halt : ∀ i : Fin m,
      (∑ j, c j * Real.exp (a j * (-s i.castSucc))) *
      (∑ j, c j * Real.exp (a j * (-s i.succ))) < 0) :
    m ≤ (List.ofFn c).signVariations := by
  classical
  by_cases hm : m = 0
  · simp [hm]
  let F (D u : ℝ) :=
    ∑ j, c j * Real.exp ((gridExponent a D j : ℝ) / ((n : ℝ) * D) * (-u))
  have hlim (u : ℝ) :
      Tendsto (fun D => F D u) atTop (𝓝 (∑ j, c j * Real.exp (a j * (-u)))) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    exact (Real.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_gridExponent j (hnonneg j)).mul_const (-u))).const_mul (c j)
  have hevent : ∀ᶠ D : ℝ in atTop,
      ∀ i : Fin m, F D (s i.castSucc) * F D (s i.succ) < 0 := by
    apply eventually_all.mpr
    intro i
    exact ((hlim (s i.castSucc)).mul (hlim (s i.succ))).eventually
      (gt_mem_nhds (halt i))
  obtain ⟨D, hD, hF⟩ := ((eventually_gt_atTop (0 : ℝ)).and hevent).exists
  let d := gridExponent a D
  let p : ℝ[X] := ∑ j, monomial (d j) (c j)
  let x (i : Fin (m + 1)) := Real.exp ((-s i) / ((n : ℝ) * D))
  have hden : 0 < (n : ℝ) * D := mul_pos (by exact_mod_cast hn) hD
  have heval (i : Fin (m + 1)) : p.eval (x i) = F D (s i) := by
    simp only [p, x, F, eval_finsetSum, eval_monomial, ← Real.exp_nat_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_div_assoc, div_mul_eq_mul_div]
  have halt' (i : Fin m) :
      p.eval (x i.castSucc) * p.eval (x i.succ) < 0 := by
    simpa only [heval] using hF i
  have hp : p ≠ 0 := by
    intro hz
    simpa [hz] using halt' ⟨0, Nat.pos_of_ne_zero hm⟩
  have hx : StrictAnti x := by
    intro i j hij
    exact Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (neg_lt_neg (hs hij)) hden)
  calc
    m ≤ p.signVariations :=
      le_signVariations_of_alternating_eval p hp x hx (fun _ => Real.exp_pos _) halt'
    _ = (List.ofFn c).signVariations :=
      polynomial_signVariations_of_monomials c d hc (gridExponent_strictAnti ha hD.le)

/-- Schwartz's Descartes bound for exponential sums. A strictly increasing
sequence of samples with consecutive values of opposite signs has at most as
many transitions as the coefficient list, in increasing base order.
Repeated bases are permitted. -/
public theorem exponentialSum_signChanges_le {n m : ℕ} (b c : Fin n → ℝ)
    (hb : ∀ i, 0 < b i) (hmono : Monotone b) (hc : ∀ i, c i ≠ 0)
    (s : Fin (m + 1) → ℝ) (hs : StrictMono s)
    (halt : ∀ i : Fin m,
      (∑ j, c j * (b j) ^ (s i.castSucc)) * (∑ j, c j * (b j) ^ (s i.succ)) < 0) :
    m ≤ (List.ofFn c).signVariations := by
  cases n with
  | zero =>
    by_cases hm : m = 0
    · simp [hm]
    · simpa using halt ⟨0, Nat.pos_of_ne_zero hm⟩
  | succ n =>
    let L := Real.log (b (Fin.last n))
    let a (i : Fin (n + 1)) := L - Real.log (b i)
    have hlog : Monotone (fun i => Real.log (b i)) :=
      fun i j hij => Real.log_le_log (hb i) (hmono hij)
    have ha : Antitone a := fun _ _ hij => sub_le_sub_left (hlog hij) _
    have ha0 (i) : 0 ≤ a i := sub_nonneg.mpr (hlog (Fin.le_last i))
    have hscale (u : ℝ) : (∑ j, c j * Real.exp (a j * (-u))) =
        (∑ j, c j * (b j) ^ u) * Real.exp (-L * u) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_assoc, Real.rpow_def_of_pos (hb j), ← Real.exp_add]
      congr 2
      dsimp [a]
      ring
    refine signVariations_of_alternating_exp_sum (Nat.succ_pos n) a c ha ha0 hc s hs ?_
    intro i
    rw [hscale, hscale, mul_mul_mul_comm]
    exact mul_neg_of_neg_of_pos (halt i) (mul_pos (Real.exp_pos _) (Real.exp_pos _))

end FivePointEnergy
