module

public import FivePointEnergy.TaskStatements.G4
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import FivePointEnergy.Tasks.G4.Task_G4_3
import FivePointEnergy.Tasks.G4.Task_G4_4.BoxSoundness
import FivePointEnergy.Tasks.G4.Task_G4_4.UpperExponent
import FivePointEnergy.Tasks.G4.Task_G4_8
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import FivePointEnergy.Tasks.G4.Task_G4_1
import FivePointEnergy.Tasks.G4.Task_G4_5
import FivePointEnergy.Tasks.G4.Task_G4_10

/-! Critical III from the diagonal convexity and left-end comparison. -/

noncomputable section

namespace FivePointEnergy.Tasks.G4.Task_G4_6

open Set FivePointEnergy.Contracts FivePointEnergy.TaskStatements.G4
open Task_G4_1 (difference_formula oppositeBase_pos crossBase_pos)

private def exponentInterval : Set ℝ := Icc 15 sPlus

private theorem exponentInterval_nonempty : (15 : ℝ) ≤ sPlus := by
  norm_num [sPlus]

private theorem witness_mem : (445 / 512 : ℝ) ∈ criticalInterval :=
  (show G4_10 from Task_G4_10.proof).1

private theorem parameter_pos {t : ℝ} (ht : t ∈ criticalInterval) : 0 < t :=
  (by norm_num : (0 : ℝ) < 55 / 64).trans_le ht.1

private def formula (s t : ℝ) : ℝ :=
  2 * oppositeBase t ^ (s / 2) + 4 * poleBase t ^ (s / 2) + 4 * crossBase t t ^ (s / 2) -
    (6 * (1 / 2 : ℝ) ^ (s / 2) + 3 * (1 / 3 : ℝ) ^ (s / 2) + (1 / 4 : ℝ) ^ (s / 2))

private theorem formula_eq {s t : ℝ} (hs : s ∈ exponentInterval) (ht : t ∈ criticalInterval) :
    difference s t = formula s t :=
  difference_formula s t (lt_of_lt_of_le (by norm_num) hs.1) (parameter_pos ht)

private theorem continuous_formula :
    Continuous (fun p : ℝ × criticalInterval => formula p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have ht := parameter_pos p.2.property
  have htne : (p.2 : ℝ) ≠ 0 := ht.ne'
  have hd₁ : (16 : ℝ) * (p.2 : ℝ) ^ 2 ≠ 0 := by positivity
  have hd₂ : (4 : ℝ) * ((p.2 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ≠ 0 := by positivity
  have he : ContinuousAt (fun q : ℝ × criticalInterval => q.1 / 2) p :=
    continuous_fst.continuousAt.div_const 2
  have hpow (base : ℝ × criticalInterval → ℝ) (hb : ContinuousAt base p)
      (hn : base p ≠ 0) : ContinuousAt (fun q => base q ^ (q.1 / 2)) p :=
    hb.rpow he (Or.inl hn)
  have hx : ContinuousAt (fun q : ℝ × criticalInterval => (q.2 : ℝ)) p :=
    continuous_subtype_val.continuousAt.comp continuous_snd.continuousAt
  have hsq := hx.pow 2
  have hconst (c : ℝ) : ContinuousAt (fun _ : ℝ × criticalInterval => c) p :=
    continuousAt_const
  have hnum := (hconst 1).add hsq
  have ho := hpow (fun q => oppositeBase q.2)
    ((hnum.pow 2).div ((hconst 16).mul hsq) hd₁) (oppositeBase_pos ht).ne'
  have hp := hpow (fun q => poleBase q.2)
    (hnum.div_const 4) (Task_G4_1.poleBase_pos p.2).ne'
  have hc := hpow (fun q => crossBase q.2 q.2)
    ((hnum.mul hnum).div ((hconst 4).mul (hsq.add hsq)) hd₂)
    (crossBase_pos (y := p.2) ht).ne'
  have h2 := hpow (fun _ => 1 / 2) continuousAt_const (by norm_num)
  have h3 := hpow (fun _ => 1 / 3) continuousAt_const (by norm_num)
  have h4 := hpow (fun _ => 1 / 4) continuousAt_const (by norm_num)
  exact ((((hconst 2).mul ho).add ((hconst 4).mul hp)).add
    ((hconst 4).mul hc)).sub
    ((((hconst 6).mul h2).add ((hconst 3).mul h3)).add h4)

private theorem continuous_formula_fixed (t : criticalInterval) : Continuous (fun s => formula s t) :=
  continuous_formula.comp (f := fun s : ℝ => (s, t))
    (continuous_id.prodMk continuous_const)

private theorem fixed_strictAnti {t : ℝ} (ht : t ∈ criticalInterval) :
    StrictAntiOn (fun s => difference s t) exponentInterval := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 15 sPlus)
  · exact (continuous_formula_fixed ⟨t, ht⟩).continuousOn.congr (fun s hs => formula_eq hs ht)
  · exact fun s hs => Task_G4_5.proof s (interior_subset hs) t ht

private theorem exists_minimizer (s : ℝ) (hs : s ∈ exponentInterval) :
    ∃ t ∈ criticalInterval, IsMinOn (difference s) criticalInterval t := by
  have hc : Continuous (fun t : criticalInterval => formula s t) :=
    continuous_formula.comp (f := fun t : criticalInterval => (s, t))
      (continuous_const.prodMk continuous_id)
  have hOn : ContinuousOn (difference s) criticalInterval := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hc.congr fun t => (formula_eq hs t.property).symm
  exact isCompact_Icc.exists_isMinOn ⟨445 / 512, witness_mem⟩ hOn

public theorem proof : G4_6Conditional := by
  classical
  intro hconv hleft
  let tMin (s : ℝ) : ℝ :=
    if hs : s ∈ exponentInterval then (exists_minimizer s hs).choose else 445 / 512
  have hmin {s : ℝ} (hs : s ∈ exponentInterval) :
      tMin s ∈ criticalInterval ∧ IsMinOn (difference s) criticalInterval (tMin s) := by
    simpa only [tMin, dite_eq_left hs] using (exists_minimizer s hs).choose_spec
  let m (s : ℝ) := difference s (tMin s)
  have hcont : ContinuousOn m exponentInterval := by
    have hK : IsCompact (univ : Set criticalInterval) := by
      let : CompactSpace criticalInterval := isCompact_iff_compactSpace.mp isCompact_Icc
      exact isCompact_univ
    have hc : Continuous (fun s => sInf ((fun t : criticalInterval => formula s t) '' univ)) :=
      hK.continuous_sInf continuous_formula
    apply hc.continuousOn.congr
    intro s hs
    apply Eq.symm
    apply IsLeast.csInf_eq
    refine ⟨⟨⟨tMin s, (hmin hs).1⟩, mem_univ _, (formula_eq hs (hmin hs).1).symm⟩, ?_⟩
    rintro _ ⟨t, -, rfl⟩
    exact ((hmin hs).2 t.property).trans_eq (formula_eq hs t.property)
  have hanti : StrictAntiOn m exponentInterval := by
    intro s hs r hr hsr
    exact ((hmin hr).2 (hmin hs).1).trans_lt (fixed_strictAnti (hmin hs).1 hs hr hsr)
  have h15 : (15 : ℝ) ∈ exponentInterval := left_mem_Icc.mpr exponentInterval_nonempty
  have hplus : sPlus ∈ exponentInterval := right_mem_Icc.mpr exponentInterval_nonempty
  have m15 : 0 < m 15 := hleft _ (hmin h15).1
  have mplus : m sPlus < 0 :=
    ((hmin hplus).2 witness_mem).trans_lt (show G4_10 from Task_G4_10.proof).2
  obtain ⟨sStar, hsStar, hz⟩ :=
    intermediate_value_Icc' exponentInterval_nonempty hcont ⟨mplus.le, m15.le⟩
  have hsOpen : sStar ∈ Ioo 15 sPlus := by
    refine ⟨lt_of_le_of_ne hsStar.1 ?_, lt_of_le_of_ne hsStar.2 ?_⟩
    · rintro rfl
      exact m15.ne' hz
    · rintro rfl
      exact mplus.ne hz
  refine ⟨sStar, hsOpen, tMin, ?_, hcont, hanti, hz, ?_, ?_⟩
  · intro s hs
    refine ⟨(hmin hs).1, fun t ht => ⟨(hmin hs).2 ht, ?_⟩⟩
    constructor
    · intro heq
      have htMin : IsMinOn (difference s) criticalInterval t := by
        intro u hu
        rw [← heq]
        exact (hmin hs).2 hu
      exact (hconv s hs).eq_of_isMinOn htMin (hmin hs).2 ht (hmin hs).1
    · rintro rfl
      rfl
  · intro s hs t ht
    have hsClosed : s ∈ exponentInterval := ⟨hs.1, hs.2.le.trans hsStar.2⟩
    have hm : m sStar < m s := hanti hsClosed hsStar hs.2
    rw [hz] at hm
    exact hm.trans_le ((hmin hsClosed).2 ht)
  · intro s hs
    have hsClosed : s ∈ exponentInterval := ⟨hsStar.1.trans hs.1.le, hs.2⟩
    have hd : difference s (tMin sStar) < m sStar :=
      fixed_strictAnti (hmin hsStar).1 hsStar hsClosed hs.1
    simpa only [hz] using hd

private theorem critical_subset_broad : criticalInterval ⊆ broadInterval := by
  intro t ht
  exact ⟨(by norm_num : (43 : ℝ) / 64 ≤ 55 / 64).trans ht.1,
    ht.2.trans (by norm_num : (56 : ℝ) / 64 ≤ 1)⟩

-- The diagonal bases have positive curvature directly: the opposite base
-- is a positive multiple of the sum of a square, a constant and an inverse square.
private theorem diagonal_strictConvex (s : ℝ) (hs : s ∈ exponentInterval) :
    StrictConvexOn ℝ criticalInterval (difference s) := by
  have hc : Convex ℝ criticalInterval := convex_Icc _ _
  have hsquare : StrictConvexOn ℝ criticalInterval (fun t : ℝ => t ^ 2) :=
    (strictConvexOn_pow (n := 2) le_rfl).subset (fun _ ht => (parameter_pos ht).le) hc
  have hinv : ConvexOn ℝ criticalInterval (fun t : ℝ => t ^ (-2 : ℤ)) :=
    ((strictConvexOn_zpow (m := -2) (by decide) (by decide)).subset
      (fun _ ht => parameter_pos ht) hc).convexOn
  have hopp : ConvexOn ℝ criticalInterval oppositeBase := by
    refine (((hsquare.convexOn.add_const 2).add hinv).smul
      (show (0 : ℝ) ≤ 1 / 16 by norm_num)).congr ?_
    intro t ht
    simp only [Pi.add_apply, smul_eq_mul, oppositeBase]
    rw [show (-2 : ℤ) = -(2 : ℤ) by decide, zpow_neg]
    field_simp [(parameter_pos ht).ne']
    ring
  have hcross : ConvexOn ℝ criticalInterval (fun t => crossBase t t) := by
    refine (hopp.smul (show (0 : ℝ) ≤ 2 by norm_num)).congr ?_
    intro t ht
    simpa only [smul_eq_mul] using (Task_G4_1.proof.diagonal_base t (critical_subset_broad ht)).symm
  have hpole : StrictConvexOn ℝ criticalInterval poleBase := by
    refine ⟨hc, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    have h := hsquare.2 hx hy hxy ha hb hab
    simp only [smul_eq_mul, poleBase] at h ⊢
    linarith
  have he : 1 < s / 2 := by
    have := hs.1
    change (15 : ℝ) ≤ s at this
    linarith
  have hpower := convexOn_rpow he.le
  have hmono := Real.strictMonoOn_rpow_Ici_of_exponent_pos (zero_lt_one.trans he)
  have hpow (f : ℝ → ℝ) (hf : ∀ t ∈ criticalInterval, 0 ≤ f t)
      (hconv : ConvexOn ℝ criticalInterval f) :
      ConvexOn ℝ criticalInterval (fun t => f t ^ (s / 2)) := by
    refine ⟨hc, ?_⟩
    intro x hx y hy a b ha hb hab
    have hx' : f x ∈ Ici 0 := hf x hx
    have hy' : f y ∈ Ici 0 := hf y hy
    exact (hmono.monotoneOn (hf _ (hc hx hy ha hb hab))
      (convex_Ici _ hx' hy' ha hb hab) (hconv.2 hx hy ha hb hab)).trans
      (hpower.2 hx' hy' ha hb hab)
  have poleSub : poleBase '' criticalInterval ⊆ Ici 0 := by
    rintro _ ⟨t, _, rfl⟩
    change 0 ≤ poleBase t
    unfold poleBase
    positivity
  -- Compose the strict pole bound using monotonicity on the entire nonnegative ray.
  have polePower : StrictConvexOn ℝ criticalInterval (fun t => poleBase t ^ (s / 2)) := by
    refine ⟨hc, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    have hx' := poleSub (mem_image_of_mem poleBase hx)
    have hy' := poleSub (mem_image_of_mem poleBase hy)
    have hm := poleSub (mem_image_of_mem poleBase (hc hx hy ha.le hb.le hab))
    exact (hmono hm (convex_Ici _ hx' hy' ha.le hb.le hab)
      (hpole.2 hx hy hxy ha hb hab)).trans_le (hpower.2 hx' hy' ha.le hb.le hab)
  have left := (hpow oppositeBase (fun t ht => (oppositeBase_pos (parameter_pos ht)).le)
    hopp).smul (show (0 : ℝ) ≤ 2 by norm_num)
  have right := (hpow (fun t => crossBase t t)
    (fun t ht => (crossBase_pos (parameter_pos ht)).le) hcross).smul
    (show (0 : ℝ) ≤ 4 by norm_num)
  have middle : StrictConvexOn ℝ criticalInterval (fun t => 4 * poleBase t ^ (s / 2)) := by
    refine ⟨hc, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    have h := polePower.2 hx hy hxy ha hb hab
    simp only [smul_eq_mul] at h ⊢
    linarith
  refine (((left.add_strictConvexOn middle).add_convexOn right).add_const
    (-(6 * (1 / 2 : ℝ) ^ (s / 2) + 3 * (1 / 3 : ℝ) ^ (s / 2) + (1 / 4 : ℝ) ^ (s / 2)))).congr ?_
  intro t ht
  simp [formula_eq hs ht, formula, smul_eq_mul, sub_eq_add_neg]

/-- Close Critical III using the verified upper-exponent certificate at `s = 15`. -/
public theorem closedProof : G4_6 := by
  apply proof diagonal_strictConvex
  intro t ht
  have hb := critical_subset_broad ht
  have boxes := Task_G4_4.BoxSoundness.proof Task_G4_1.proof Task_G4_3.proof Task_G4_8.proof
  exact Task_G4_4.UpperExponent.proof boxes 15 (by norm_num : (15 : ℝ) ∈ Icc (59 / 4) 15)
    t hb t hb

end FivePointEnergy.Tasks.G4.Task_G4_6
