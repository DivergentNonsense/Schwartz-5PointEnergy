module

public import FivePointEnergy.TaskStatements.G0
import FivePointEnergy.Contracts.EndgameBridge
import FivePointEnergy.Tasks.G0.Task_G0_4.Auxiliary

/-! The phase transition and the closed endpoint from the registered inputs. -/

namespace FivePointEnergy.Tasks.G0.Task_G0_4

open Set FivePointEnergy FivePointEnergy.Contracts FivePointEnergy.TaskStatements.G0

private theorem transfer_minimum {F : ℝ → ℝ} {X Y : Config 5} (hY : Minimizes F Y)
    (hX : Valid X) (henergy : energy F X ≤ energy F Y) : Minimizes F X :=
  ⟨hX, fun Z hZ => henergy.trans (hY.2 Z hZ)⟩

private theorem minimum_of_congruent {F : ℝ → ℝ} {X Y : Config 5}
    (hY : Minimizes F Y) (h : Congruent X Y) : Minimizes F X :=
  transfer_minimum hY ((valid_congruent h).mpr hY.1) (energy_congruent F h).le

private theorem positive_parameter {t : ℝ} (ht : t ∈ criticalInterval) : 0 < t :=
  (by norm_num : (0 : ℝ) < 55 / 64).trans_le ht.1

private theorem pyramid_shape {t : ℝ} (ht : 0 < t) : isPyramid (pyramid t) :=
  ⟨t, ht, LinearIsometryEquiv.refl ℝ E3, Equiv.refl _, fun _ => rfl⟩

private theorem nonTBP_minimum (inputs : PhaseInputs) (aux : AuxiliaryComparisons)
    {s : ℝ} (hs : 0 < s) (hupper : s ≤ sPlus) {X : Config 5}
    (hmin : Minimizes (riesz s) X) (hnot : ¬ Congruent X tbp) :
    15 < s ∧ ∃ t ∈ criticalInterval, Congruent X (pyramid t) := by
  have hle := hmin.2 tbp tbp_valid
  have hi := inputs.interpolation
  by_cases h6 : s ≤ 6
  · exact (not_lt_of_ge hle (hi.1 s ⟨hs, h6⟩ X hmin.1
      (aux.g4 X hmin.1 hnot) (aux.g6 X hmin.1 hnot))).elim
  by_cases h13 : s ≤ 13
  · exact (not_lt_of_ge hle (hi.2.1 s ⟨(lt_of_not_ge h6).le, h13⟩ X hmin.1
      (aux.g5 X hmin.1 hnot) (aux.g10SharpSharp X hmin.1 hnot))).elim
  have hs' : s ∈ Icc (13 : ℝ) sPlus := ⟨(lt_of_not_ge h13).le, hupper⟩
  have hrep : ∃ p ∈ upsilon, Congruent X (avatar p) := by
    by_contra h
    exact not_lt_of_ge hle (hi.2.2 s hs' X hmin.1
      (aux.g5Flat X hmin.1 hnot) (aux.g10SharpOutside X hmin.1 hnot h))
  obtain ⟨p, hp, hcong⟩ := hrep
  have havatar : Minimizes (riesz s) (avatar p) :=
    transfer_minimum hmin ((valid_congruent hcong).mp hmin.1)
      (energy_congruent (riesz s) hcong).symm.le
  obtain ⟨h15, t, ht, rfl⟩ :=
    diagonal_region_of_minimizes_on_upsilon inputs.symmetrization inputs.criticalI
      inputs.criticalII hs' hp havatar
  exact ⟨h15, t, ht, hcong⟩

private theorem minimum_below (inputs : PhaseInputs) (aux : AuxiliaryComparisons)
    {sStar : ℝ} (hStar : sStar ∈ Ioo 15 sPlus)
    (hbelow : ∀ s ∈ Ico 15 sStar, ∀ t ∈ criticalInterval, 0 < difference s t)
    {s : ℝ} (hs : 0 < s) (hlt : s < sStar) (X : Config 5) :
    Minimizes (riesz s) X ↔ Congruent X tbp := by
  have classify {Y : Config 5} (hY : Minimizes (riesz s) Y) : Congruent Y tbp := by
    by_contra hnot
    obtain ⟨h15, t, ht, hcong⟩ :=
      nonTBP_minimum inputs aux hs (hlt.trans hStar.2).le hY hnot
    have hpos := hbelow s ⟨h15.le, hlt⟩ t ht
    have hle := hY.2 tbp tbp_valid
    rw [energy_congruent _ hcong] at hle
    exact (not_lt_of_ge hle) (sub_pos.mp hpos)
  refine ⟨classify, ?_⟩
  intro h
  obtain ⟨Y, hY⟩ := inputs.existence s hs
  have hTBP := transfer_minimum hY tbp_valid (energy_congruent _ (classify hY)).symm.le
  exact minimum_of_congruent hTBP h

private theorem diagonal_minimum {s t t₀ : ℝ} {Y : Config 5}
    (hY : Minimizes (riesz s) Y) (hcong : Congruent Y (pyramid t))
    (hvalid : Valid (pyramid t₀))
    (hdiag : difference s t₀ ≤ difference s t ∧
      (difference s t₀ = difference s t ↔ t = t₀)) : Congruent Y (pyramid t₀) := by
  have hle := hY.2 _ hvalid
  rw [energy_congruent _ hcong] at hle
  have hle' : difference s t ≤ difference s t₀ := sub_le_sub_right hle _
  exact hdiag.2.mp (hdiag.1.antisymm hle') ▸ hcong

private theorem minimum_at (inputs : PhaseInputs) (aux : AuxiliaryComparisons)
    {s t₀ : ℝ} (hs : s ∈ Ioo 15 sPlus) (ht₀ : t₀ ∈ criticalInterval)
    (hzero : difference s t₀ = 0)
    (hdiag : ∀ t ∈ criticalInterval, difference s t₀ ≤ difference s t ∧
      (difference s t₀ = difference s t ↔ t = t₀)) (X : Config 5) :
    Minimizes (riesz s) X ↔ Congruent X tbp ∨ Congruent X (pyramid t₀) := by
  have hpos : 0 < s := (by norm_num : (0 : ℝ) < 15).trans hs.1
  have hvalid := pyramid_valid_of_pos (positive_parameter ht₀)
  have classify {Y : Config 5} (hY : Minimizes (riesz s) Y) :
      Congruent Y tbp ∨ Congruent Y (pyramid t₀) := by
    by_cases h : Congruent Y tbp
    · exact Or.inl h
    obtain ⟨_, t, ht, hcong⟩ := nonTBP_minimum inputs aux hpos hs.2.le hY h
    exact Or.inr (diagonal_minimum hY hcong hvalid (hdiag _ ht))
  refine ⟨classify, ?_⟩
  intro h
  obtain ⟨Y, hY⟩ := inputs.existence s hpos
  have hEqual : energy (riesz s) (pyramid t₀) = energy (riesz s) tbp := sub_eq_zero.mp hzero
  have hTBP : Minimizes (riesz s) tbp := by
    apply transfer_minimum hY tbp_valid
    rcases classify hY with hYtbp | hYpyr
    · exact (energy_congruent _ hYtbp).symm.le
    · rw [energy_congruent _ hYpyr, hEqual]
  rcases h with htbp | hpyr
  · exact minimum_of_congruent hTBP htbp
  · exact minimum_of_congruent (transfer_minimum hTBP hvalid hEqual.le) hpyr

private theorem minimum_above (inputs : PhaseInputs) (aux : AuxiliaryComparisons)
    {sStar s t₀ tw : ℝ} (hStar : sStar ∈ Ioo 15 sPlus) (hs : s ∈ Ioc sStar sPlus)
    (ht₀ : t₀ ∈ criticalInterval) (htw : tw ∈ criticalInterval)
    (hw : difference s tw < 0)
    (hdiag : ∀ t ∈ criticalInterval, difference s t₀ ≤ difference s t ∧
      (difference s t₀ = difference s t ↔ t = t₀)) :
    Valid (pyramid t₀) ∧ isPyramid (pyramid t₀) ∧
      ∀ X : Config 5, Minimizes (riesz s) X ↔ Congruent X (pyramid t₀) := by
  have hpos : 0 < s := (by norm_num : (0 : ℝ) < 15).trans (hStar.1.trans hs.1)
  have hvalid := pyramid_valid_of_pos (positive_parameter ht₀)
  have classify {Y : Config 5} (hY : Minimizes (riesz s) Y) : Congruent Y (pyramid t₀) := by
    have hnot : ¬ Congruent Y tbp := by
      intro hy
      have hle := hY.2 _ (pyramid_valid_of_pos (positive_parameter htw))
      rw [energy_congruent _ hy] at hle
      exact (not_lt_of_ge hle) (sub_neg.mp hw)
    obtain ⟨_, t, ht, hcong⟩ := nonTBP_minimum inputs aux hpos hs.2 hY hnot
    exact diagonal_minimum hY hcong hvalid (hdiag _ ht)
  refine ⟨hvalid, pyramid_shape (positive_parameter ht₀), fun X => ⟨classify, ?_⟩⟩
  intro h
  obtain ⟨Y, hY⟩ := inputs.existence s hpos
  exact minimum_of_congruent
    (transfer_minimum hY hvalid (energy_congruent _ (classify hY)).symm.le) h

private theorem phase_unique {r s : ℝ} (hr : PhaseTransitionAt r) (hs : PhaseTransitionAt s) :
    r = s := by
  have exclude {a b : ℝ} (ha : PhaseTransitionAt a) (hb : PhaseTransitionAt b) :
      ¬ a < b := by
    intro hab
    obtain ⟨P, _, _, hnot, hmin⟩ := ha.2.2.1
    have hself : Congruent P P :=
      ⟨LinearIsometryEquiv.refl ℝ E3, Equiv.refl _, fun _ => rfl⟩
    have hm := (hmin P).mpr (Or.inr hself)
    exact hnot ((hb.2.1 a P ((by norm_num : (0 : ℝ) < 15).trans ha.1.1) hab).mp hm)
  exact (le_of_not_gt (exclude hs hr)).antisymm (le_of_not_gt (exclude hr hs))

private theorem phase_and_endpoint (geometry : G0_1) (inputs : PhaseInputs)
    (aux : AuxiliaryComparisons) : PhaseTransition ∧ UpperEndpoint := by
  obtain ⟨sStar, hStar, t, hdiag, _, _, hzero, hbelow, habove⟩ := inputs.criticalIII
  have atStar := hdiag sStar ⟨hStar.1.le, hStar.2.le⟩
  have after (s : ℝ) (hs : s ∈ Ioc sStar sPlus) :
      ∃ P : Config 5, Valid P ∧ isPyramid P ∧
        ∀ X : Config 5, Minimizes (riesz s) X ↔ Congruent X P := by
    have h := hdiag s ⟨(hStar.1.trans hs.1).le, hs.2⟩
    exact ⟨pyramid (t s), minimum_above inputs aux hStar hs h.1 atStar.1 (habove s hs) h.2⟩
  have hphase : PhaseTransitionAt sStar := by
    refine ⟨hStar, fun s X hs hlt => minimum_below inputs aux hStar hbelow hs hlt X,
      ⟨pyramid (t sStar), pyramid_valid_of_pos (positive_parameter atStar.1),
        pyramid_shape (positive_parameter atStar.1), geometry.pyramidNotTBP _ atStar.1,
        minimum_at inputs aux hStar atStar.1 hzero atStar.2⟩, ?_⟩
    intro s hs
    exact after s ⟨hs.1, hs.2.le⟩
  exact ⟨⟨sStar, hphase, fun _ h => phase_unique h hphase⟩, after sPlus ⟨hStar.2, le_rfl⟩⟩

/-- The phase transition on the open upper interval, given the registered inputs. -/
public theorem phaseTransition_of_inputs (geometry : G0_1) (inputs : PhaseInputs) :
    PhaseTransition :=
  (phase_and_endpoint geometry inputs (Auxiliary.auxiliaryComparisons_of_inputs inputs)).1

/-- The unique minimizing class at the closed right endpoint. -/
public theorem upperEndpoint_of_inputs (geometry : G0_1) (inputs : PhaseInputs) :
    UpperEndpoint :=
  (phase_and_endpoint geometry inputs (Auxiliary.auxiliaryComparisons_of_inputs inputs)).2

/-- The registered assembly of the auxiliary comparisons and transition conclusions. -/
public theorem proof : G0_4 := by
  intro geometry inputs
  have aux := Auxiliary.auxiliaryComparisons_of_inputs inputs
  exact ⟨aux, phase_and_endpoint geometry inputs aux⟩

end FivePointEnergy.Tasks.G0.Task_G0_4
