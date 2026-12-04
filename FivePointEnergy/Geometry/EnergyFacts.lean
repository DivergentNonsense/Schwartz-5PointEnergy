module

public import FivePointEnergy.Geometry.Basic
public import FivePointEnergy.Prerequisites.TumanovChecks
import Mathlib.Topology.Algebra.Monoid.FunOnFinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped InnerProductSpace BigOperators

public section

namespace FivePointEnergy

/-- The polynomial sphere energy is continuous even at repeated labels. -/
theorem continuous_energy {n : ℕ} {F : ℝ → ℝ} (hF : Continuous F) :
    Continuous (fun X : Config n => energy F X) := by
  unfold energy
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  by_cases hij : i < j
  · simp only [ite_eq_left hij, chordSq]
    apply hF.comp
    have hi : Continuous (fun X : Config n => (X i : E3)) :=
      continuous_subtype_val.comp (continuous_apply i)
    have hj : Continuous (fun X : Config n => (X j : E3)) :=
      continuous_subtype_val.comp (continuous_apply j)
    exact (hi.dist hj).pow 2
  · simp only [ite_eq_right hij]
    exact continuous_const

/-- Tumanov's inner-product energy, including coincident labelled points. -/
@[expose] noncomputable def tumanovEnergy {n : ℕ} (X : Config n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i < j then (1 + ⟪(X i : E3), (X j : E3)⟫_ℝ) ^ 2 else 0

theorem energy_G2_eq_tumanovEnergy {n : ℕ} (X : Config n) :
    energy (G 2) X = 4 * tumanovEnergy X := by
  unfold energy tumanovEnergy
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · simp only [ite_eq_left hij, G, chordSq, dist_eq_norm]
    exact biquadratic_chord_eq (X i : E3) (X j : E3)
      (SphericalGeometry.sphere_norm _) (SphericalGeometry.sphere_norm _)
  · simp [hij]

private theorem twice_energy {n : ℕ} (F : ℝ → ℝ) (X : Config n) :
    2 * energy F X =
      ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then F (chordSq (X i) (X j)) else 0 := by
  let f (i j : Fin n) := if i < j then F (chordSq (X i) (X j)) else 0
  have hswap : ∑ i : Fin n, ∑ j : Fin n, f j i = energy F X := by
    rw [Finset.sum_comm]
    rfl
  calc
    2 * energy F X = energy F X + energy F X := two_mul _
    _ = (∑ i : Fin n, ∑ j : Fin n, f i j) + ∑ i : Fin n, ∑ j : Fin n, f j i := by
      rw [hswap]
      rfl
    _ = ∑ i : Fin n, ∑ j : Fin n, (f i j + f j i) := by
      simp only [Finset.sum_add_distrib]
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [f, hij, not_lt_of_ge hij.le, hij.ne]
      · simp [f]
      · simp [f, hji, not_lt_of_ge hji.le, hji.ne.symm, chordSq_comm (X j) (X i)]

/-- Energy is invariant under an orthogonal map and arbitrary relabelling. -/
theorem energy_congruent {n : ℕ} {X Y : Config n} (F : ℝ → ℝ)
    (h : Congruent X Y) : energy F X = energy F Y := by
  obtain ⟨Q, σ, hQ⟩ := h
  have hp (i j : Fin n) : chordSq (X i) (X j) = chordSq (Y (σ i)) (Y (σ j)) := by
    unfold chordSq
    rw [← hQ i, ← hQ j, Q.dist_map]
  have hne (i j : Fin n) : i ≠ j ↔ σ i ≠ σ j := by simp
  let f (i j : Fin n) := if i ≠ j then F (chordSq (Y i) (Y j)) else 0
  have he :
      2 * energy F X = 2 * energy F Y := by
    rw [twice_energy, twice_energy]
    calc
      _ = ∑ i : Fin n, ∑ j : Fin n, f (σ i) (σ j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        change (if i ≠ j then F (chordSq (X i) (X j)) else 0) =
          (if σ i ≠ σ j then F (chordSq (Y (σ i)) (Y (σ j))) else 0)
        by_cases h : i ≠ j
        · simp [h, (hne i j).mp h, hp]
        · have hsym : ¬ (σ i ≠ σ j) := fun hn => h ((hne i j).mpr hn)
          simp [h, hsym]
      _ = ∑ i : Fin n, ∑ j : Fin n, f (σ i) j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact Equiv.sum_comp σ (fun j => f (σ i) j)
      _ = _ := Equiv.sum_comp σ (fun i => ∑ j : Fin n, f i j)
  linarith

theorem valid_congruent {n : ℕ} {X Y : Config n} (h : Congruent X Y) :
    Valid X ↔ Valid Y := by
  obtain ⟨Q, σ, hQ⟩ := h
  constructor
  · intro hX i j hij
    have hpre : X (σ.symm i) = X (σ.symm j) := by
      apply Subtype.ext
      apply Q.injective
      rw [hQ, hQ]
      simpa only [Equiv.apply_symm_apply] using congrArg Subtype.val hij
    exact σ.symm.injective (hX hpre)
  · intro hY i j hij
    apply σ.injective
    apply hY
    apply Subtype.ext
    rw [← hQ, ← hQ, hij]

/-- The linear auxiliary potential is minimized by configurations with zero centroid. -/
theorem energy_G1_eq {n : ℕ} (X : Config n) :
    energy (G 1) X = (n : ℝ) * (n - 2 : ℝ) + ‖∑ i : Fin n, (X i : E3)‖ ^ 2 := by
  have hpair (i j : Fin n) :
      (if i ≠ j then G 1 (chordSq (X i) (X j)) else 0) =
      (2 + 2 * ⟪(X i : E3), (X j : E3)⟫_ℝ) - (if i = j then 4 else 0) := by
    by_cases h : i = j
    · subst j
      rw [ite_eq_right (fun hn : i ≠ i => hn rfl), ite_eq_left rfl,
        real_inner_self_eq_norm_sq, SphericalGeometry.sphere_norm]
      ring
    · rw [ite_eq_left (show i ≠ j from h), ite_eq_right h]
      simp only [sub_zero, G, pow_one, chordSq, dist_eq_norm, norm_sub_sq_real,
        SphericalGeometry.sphere_norm]
      ring
  have hdiag : (∑ i : Fin n, ∑ j : Fin n, if i = j then (4 : ℝ) else 0) = 4 * n := by
    simp [mul_comm]
  have hinner :
      (∑ i : Fin n, ∑ j : Fin n, ⟪(X i : E3), (X j : E3)⟫_ℝ) =
      ‖∑ i : Fin n, (X i : E3)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum]
  have h := twice_energy (G 1) X
  simp only [hpair, Finset.sum_sub_distrib] at h
  rw [hdiag] at h
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [hinner] at h
  linarith
end FivePointEnergy
