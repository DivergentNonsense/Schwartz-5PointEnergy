module

public import FivePointEnergy.Geometry.Regions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace FivePointEnergy

/-- The coordinate box obtained by reflecting the third point's height interval about zero. -/
def upsilonStarBox : Set Parameters :=
  {p | (433 : ℝ) ≤ 512 * p 0 0 ∧ 512 * p 0 0 ≤ 498 ∧ p 0 1 = 0 ∧
    -16 ≤ 512 * p 1 0 ∧ 512 * p 1 0 ≤ 16 ∧
    -464 ≤ 512 * p 1 1 ∧ 512 * p 1 1 ≤ -349 ∧
    -498 ≤ 512 * p 2 0 ∧ 512 * p 2 0 ≤ -400 ∧
    -24 ≤ 512 * p 2 1 ∧ 512 * p 2 1 ≤ 24 ∧
    -16 ≤ 512 * p 3 0 ∧ 512 * p 3 0 ≤ 16 ∧
    349 ≤ 512 * p 3 1 ∧ 512 * p 3 1 ≤ 464}

/-- The starred competing region, with the same norm ordering as `upsilon`. -/
def upsilonStar : Set Parameters :=
  {p | (∀ j : Fin 3, ‖p j.succ‖ ≤ ‖p 0‖) ∧ p ∈ upsilonStarBox}

theorem upsilon_subset_omega : upsilon ⊆ omega := by
  intro p hp
  simp only [upsilon, Set.mem_ofPred_eq] at hp
  rcases hp with ⟨hmax, hx0l, hx0u, hy0, _, _, _, hy1u, _, hx2u, hy2l, _, _, _, hy3l, _⟩
  have h0pos : 0 < p 0 0 := by linarith
  have hn0 : ‖p 0‖ = p 0 0 := by
    apply (sq_eq_sq₀ (norm_nonneg _) h0pos.le).mp
    rw [plane_norm_sq, hy0]
    ring
  have hfar : ∀ j : Fin 4, (1 : ℝ) / 2 < ‖p j‖ := by
    intro j
    fin_cases j
    · change (1 : ℝ) / 2 < ‖p 0‖
      rw [hn0]
      linarith
    · change (1 : ℝ) / 2 < ‖p 1‖
      have h : |p 1 1| ≤ ‖p 1‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p 1) (1 : Fin 2)
      linarith [neg_le_abs (p 1 1)]
    · change (1 : ℝ) / 2 < ‖p 2‖
      have h : |p 2 0| ≤ ‖p 2‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p 2) (0 : Fin 2)
      linarith [neg_le_abs (p 2 0)]
    · change (1 : ℝ) / 2 < ‖p 3‖
      have h : |p 3 1| ≤ ‖p 3‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p 3) (1 : Fin 2)
      linarith [le_abs_self (p 3 1)]
  have heven : evenAvatar p := by
    classical
    unfold evenAvatar
    have hfilter :
        Finset.univ.filter (fun j : Fin 4 => ‖p j‖ ≤ (1 : ℝ) / 2) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun {j} _ => (hfar j).not_ge)
    rw [hfilter, Finset.card_empty]
    exact ⟨0, rfl⟩
  simp only [omega, Set.mem_ofPred_eq]
  refine ⟨heven, ?_, ?_, ?_, ?_, h0pos, ?_, hy0⟩
  · intro j
    refine ⟨hmax j, (hmax j).trans_lt ?_⟩
    rw [hn0]
    linarith
  · linarith
  · linarith
  · linarith
  · linarith

theorem upsilonStarBox_inter_omega : upsilonStarBox ∩ omega = upsilon := by
  ext p
  constructor
  · rintro ⟨hbox, hω⟩
    rcases hbox with ⟨hx0l, hx0u, hy0, hx1l, hx1u, hy1l, hy1u,
      hx2l, hx2u, _, hy2u, hx3l, hx3u, hy3l, hy3u⟩
    rcases hω with ⟨_, hmax, _, _, hy2l, _⟩
    exact ⟨fun j => (hmax j).1, hx0l, hx0u, hy0, hx1l, hx1u, hy1l, hy1u,
      hx2l, hx2u, mul_nonneg (by norm_num) hy2l, hy2u, hx3l, hx3u, hy3l, hy3u⟩
  · intro hp
    refine ⟨?_, upsilon_subset_omega hp⟩
    rcases hp with ⟨_, hx0l, hx0u, hy0, hx1l, hx1u, hy1l, hy1u,
      hx2l, hx2u, hy2l, hy2u, hx3l, hx3u, hy3l, hy3u⟩
    exact ⟨hx0l, hx0u, hy0, hx1l, hx1u, hy1l, hy1u, hx2l, hx2u,
      (by norm_num : (-24 : ℝ) ≤ 0).trans hy2l, hy2u, hx3l, hx3u, hy3l, hy3u⟩

theorem upsilonStar_inter_omega : upsilonStar ∩ omega = upsilon ∩ omega := by
  ext p
  constructor
  · rintro ⟨⟨_, hbox⟩, hω⟩
    have hp : p ∈ upsilonStarBox ∩ omega := ⟨hbox, hω⟩
    rw [upsilonStarBox_inter_omega] at hp
    exact ⟨hp, hω⟩
  · rintro ⟨hp, hω⟩
    have hp' := hp
    rw [← upsilonStarBox_inter_omega] at hp'
    exact ⟨⟨hp.1, hp'.1⟩, hω⟩

theorem upsilon_disjoint_omega0 : Disjoint upsilon omega0 := by
  rw [Set.disjoint_left]
  intro p hp hlocal
  simp only [upsilon, Set.mem_ofPred_eq] at hp
  rcases hp with ⟨_, _, hupper, _⟩
  rcases hlocal with ⟨q, hq, rfl⟩
  change 512 * q 0 ≤ 498 at hupper
  have hcenter := hq 0
  change |q 0 - 1| ≤ (1 : ℝ) / 2 ^ (17 : ℕ) at hcenter
  norm_num at hcenter
  linarith [(abs_le.mp hcenter).1]

theorem upsilon_axisSymmetric_broad {p : Parameters}
    (hp : p ∈ upsilon ∩ axisSymmetric) :
    ∃ x ∈ broadInterval, ∃ y ∈ broadInterval, p = axisParameters x y := by
  rcases hp with ⟨hu, hs⟩
  rcases hs with ⟨x, y, _, _, rfl⟩
  simp only [upsilon, Set.mem_ofPred_eq] at hu
  rcases hu with ⟨_, hxlo, hxhi, _, _, _, _, _, _, _, _, _, _, _, hylo, hyhi⟩
  change 433 ≤ 512 * x at hxlo
  change 512 * x ≤ 498 at hxhi
  change 349 ≤ 512 * y at hylo
  change 512 * y ≤ 464 at hyhi
  refine ⟨x, ?_, y, ?_, rfl⟩
  · change (43 : ℝ) / 64 ≤ x ∧ x ≤ 1
    constructor <;> linarith
  · change (43 : ℝ) / 64 ≤ y ∧ y ≤ 1
    constructor <;> linarith

end FivePointEnergy
