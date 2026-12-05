module

public import FivePointEnergy.TaskStatements.G4
import Mathlib.Analysis.Calculus.Deriv.MeanValue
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

end FivePointEnergy.Tasks.G4.Task_G4_6
