module

public import FivePointEnergy.TaskStatements.G1
import FivePointEnergy.Tasks.G1.Task_G1_5.Stationary
import SphericalGeometry.Foundation.Orthogonal
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Geometric obstructions to a minimizer of the squared inner-product potential. -/

@[expose] public section

noncomputable section

open scoped BigOperators InnerProductSpace

namespace FivePointEnergy.Tasks.G1.Task_G1_5.Geometry

open FivePointEnergy.TaskStatements.G1

private def pairPotential (p q : UnitSphere) : ℝ :=
  (1 + ⟪(p : E3), (q : E3)⟫_ℝ) ^ 2

private theorem inner_self_unit (p : UnitSphere) : ⟪(p : E3), (p : E3)⟫_ℝ = 1 := by
  simp

private theorem energy_eq_of_congruent {X Y : Config 5} (h : Congruent X Y) :
    tumanovEnergy X = tumanovEnergy Y := by
  have hh := energy_congruent (G 2) h
  rw [energy_G2_eq_tumanovEnergy, energy_G2_eq_tumanovEnergy] at hh
  linarith

private theorem energy_le {X : Config 5} (minimizer : TumanovMinimizer X) :
    tumanovEnergy X ≤ 27 / 4 := by
  simpa only [tumanovEnergy_tbp] using minimizer tbp

private theorem inner_gt_of_close_to_antipode {p q : UnitSphere}
    (h : pairPotential p q ≤ 1 / 12) : (71 : ℝ) / 100 < -⟪(p : E3), (q : E3)⟫_ℝ := by
  by_contra! hbound
  have hs : (29 : ℝ) / 100 ≤ 1 + ⟪(p : E3), (q : E3)⟫_ℝ := by linarith
  have hs2 := pow_le_pow_left₀ (by norm_num) hs 2
  unfold pairPotential at h
  linarith only [h, hs2]

private theorem inner_pos_of_close_to_antipode {p a b : UnitSphere}
    (ha : (71 : ℝ) / 100 < -⟪(p : E3), (a : E3)⟫_ℝ)
    (hb : (71 : ℝ) / 100 < -⟪(p : E3), (b : E3)⟫_ℝ) :
    0 < ⟪(a : E3), (b : E3)⟫_ℝ := by
  have hnorm : (142 : ℝ) / 100 < ‖(a : E3) + (b : E3)‖ := calc
    _ < ⟪-(p : E3), (a : E3) + (b : E3)⟫_ℝ := by
      rw [inner_neg_left, inner_add_right]
      linarith
    _ ≤ _ := by simpa using real_inner_le_norm (-(p : E3)) ((a : E3) + (b : E3))
  have hsq := pow_lt_pow_left₀ hnorm (by norm_num) (show 2 ≠ 0 by decide)
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    inner_add_right, inner_self_unit a, inner_self_unit b] at hsq
  simp only [real_inner_comm (b : E3) (a : E3)] at hsq
  have hnum : (2 : ℝ) < (142 / 100 : ℝ) ^ 2 := by norm_num
  -- Put the two cross terms in the same orientation before the linear comparison.
  calc
    0 < (1 + ⟪(b : E3), (a : E3)⟫_ℝ + (⟪(b : E3), (a : E3)⟫_ℝ + 1) - 2) / 2 := by
      linarith only [hnum.trans hsq]
    _ = ⟪(a : E3), (b : E3)⟫_ℝ := by rw [real_inner_comm (b : E3) (a : E3)]; ring

private theorem pairPotential_gt_one {a b : UnitSphere} (h : 0 < ⟪(a : E3), (b : E3)⟫_ℝ) :
    1 < pairPotential a b := by
  unfold pairPotential
  have hh : (1 : ℝ) < 1 + ⟪(a : E3), (b : E3)⟫_ℝ := by linarith
  simpa using pow_lt_pow_left₀ hh zero_le_one (show 2 ≠ 0 by decide)

private theorem no_initial_collision {Y : Config 5} (hy : tumanovEnergy Y ≤ 27 / 4) :
    Y 0 ≠ Y 1 := by
  intro h01
  let Z : Config 4 := ![Y 0, Y 2, Y 3, Y 4]
  have hZ := tumanovEnergy_four_ge Z
  have collision : tumanovEnergy Y = 4 + tumanovEnergy Z +
      (pairPotential (Y 0) (Y 2) + pairPotential (Y 0) (Y 3) + pairPotential (Y 0) (Y 4)) := by
    norm_num [tumanovEnergy, pairPotential, Z, Fin.sum_univ_succ, ← h01, inner_self_unit]
    ring
  have nonneg (p q : UnitSphere) : 0 ≤ pairPotential p q := sq_nonneg _
  have h2 : pairPotential (Y 0) (Y 2) ≤ 1 / 12 :=
    by linarith [nonneg (Y 0) (Y 3), nonneg (Y 0) (Y 4)]
  have h3 : pairPotential (Y 0) (Y 3) ≤ 1 / 12 :=
    by linarith [nonneg (Y 0) (Y 2), nonneg (Y 0) (Y 4)]
  have h4 : pairPotential (Y 0) (Y 4) ≤ 1 / 12 :=
    by linarith [nonneg (Y 0) (Y 2), nonneg (Y 0) (Y 3)]
  have h23 := pairPotential_gt_one (inner_pos_of_close_to_antipode
    (inner_gt_of_close_to_antipode h2) (inner_gt_of_close_to_antipode h3))
  have h24 := pairPotential_gt_one (inner_pos_of_close_to_antipode
    (inner_gt_of_close_to_antipode h2) (inner_gt_of_close_to_antipode h4))
  have h34 := pairPotential_gt_one (inner_pos_of_close_to_antipode
    (inner_gt_of_close_to_antipode h3) (inner_gt_of_close_to_antipode h4))
  have expand : tumanovEnergy Z =
      pairPotential (Y 0) (Y 2) + pairPotential (Y 0) (Y 3) + pairPotential (Y 0) (Y 4) +
      pairPotential (Y 2) (Y 3) + pairPotential (Y 2) (Y 4) + pairPotential (Y 3) (Y 4) := by
    norm_num [tumanovEnergy, pairPotential, Z, Fin.sum_univ_succ]
    ring
  linarith [nonneg (Y 0) (Y 2), nonneg (Y 0) (Y 3), nonneg (Y 0) (Y 4)]

/-- Every minimizer has distinct labelled points. -/
theorem valid_of_minimizer {X : Config 5} (minimizer : TumanovMinimizer X) : Valid X := by
  intro i j heq
  by_contra hij
  let first : Fin 2 → Fin 5 := ![0, 1]
  let chosen : Fin 2 → Fin 5 := ![i, j]
  have hf : Function.Injective first := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [first]
  have hg : Function.Injective chosen := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [chosen, Ne.symm hij]
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair first chosen hf hg
  let Y : Config 5 := fun k => X (σ k)
  have congruent : Congruent X Y :=
    ⟨LinearIsometryEquiv.refl ℝ E3, σ.symm, fun k => by simp [Y]⟩
  have hy : tumanovEnergy Y ≤ 27 / 4 := (energy_eq_of_congruent congruent).symm.trans_le (energy_le minimizer)
  have h0 : σ 0 = i := hσ 0
  have h1 : σ 1 = j := hσ 1
  exact no_initial_collision hy (by simpa only [Y, h0, h1] using heq)

private theorem full_pair_sum (Y : Config 5) :
    (∑ i : Fin 5, ∑ j : Fin 5, pairPotential (Y i) (Y j)) = 2 * tumanovEnergy Y + 20 := by
  simpa [Stationary.orderedEnergy, pairPotential] using
    (Stationary.orderedEnergy_eq Y).trans (by norm_num)

/-- On a plane of height `c`, the trace of the planar covariance is `5(1-c²)`.
The squared Hilbert–Schmidt norm is at least one half of the squared trace. The
remaining terms in the energy are nonnegative, apart from removing the diagonal. -/
private theorem planar_energy_ge (Y : Config 5) (c : ℝ)
    (hY : ∀ i, (Y i : E3) 2 = c) : (35 : ℝ) / 4 ≤ tumanovEnergy Y := by
  let x (i : Fin 5) := (Y i : E3) 0
  let y (i : Fin 5) := (Y i : E3) 1
  let A := 1 + c ^ 2
  let sx := ∑ i, x i ^ 2
  let sy := ∑ i, y i ^ 2
  have inner_xy (i j : Fin 5) :
      ⟪(Y i : E3), (Y j : E3)⟫_ℝ = x i * x j + y i * y j + c ^ 2 := by
    simp only [x, y, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three, hY]
    ring
  have trace_term (i : Fin 5) : x i ^ 2 + y i ^ 2 = 1 - c ^ 2 := by
    have h := inner_xy i i
    rw [inner_self_unit] at h
    nlinarith only [h]
  have trace : sx + sy = 5 * (1 - c ^ 2) := by
    dsimp only [sx, sy]
    rw [← Finset.sum_add_distrib]
    simp_rw [trace_term]
    norm_num
    ring
  have trace_sq : (sx + sy) ^ 2 = (5 * (1 - c ^ 2)) ^ 2 :=
    congrArg (fun z : ℝ => z ^ 2) trace
  have expanded : (∑ i : Fin 5, ∑ j : Fin 5, pairPotential (Y i) (Y j)) =
      25 * A ^ 2 + (2 * A) * (∑ i, x i)^2 + (2 * A) * (∑ i, y i)^2 +
      sx ^ 2 + sy ^ 2 + 2 * (∑ i, x i * y i) ^ 2 := by
    have exp_pair (i j : Fin 5) : pairPotential (Y i) (Y j) =
        A ^ 2 + (2 * A) * (x i * x j) + (2 * A) * (y i * y j) +
        x i ^ 2 * x j ^ 2 + y i ^ 2 * y j ^ 2 + 2 * ((x i * y i) * (x j * y j)) := by
      rw [pairPotential, inner_xy]
      dsimp only [A]
      ring
    simp_rw [exp_pair]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sx, sy, sq]
    norm_num
    simp only [← Finset.sum_mul]
    ring
  have hnorm : 25 * A ^ 2 + (5 * (1 - c ^ 2)) ^ 2 / 2 =
      75 / 2 + 25 * c ^ 2 + (75 / 2) * c ^ 4 := by
    dsimp only [A]
    ring
  have hxpos : 0 ≤ (2 * A) * (∑ i, x i) ^ 2 := by dsimp only [A]; positivity
  have hypos : 0 ≤ (2 * A) * (∑ i, y i) ^ 2 := by dsimp only [A]; positivity
  have hp : 0 ≤ c ^ 4 := by positivity
  rw [full_pair_sum] at expanded
  nlinarith only [expanded, trace_sq, sq_nonneg (sx - sy), hnorm, hxpos, hypos,
    sq_nonneg (∑ i, x i * y i), sq_nonneg c, hp]

/-- An affine-plane configuration has energy at least `35/4`, above the TBP bound. -/
theorem noncoplanar_of_minimizer {X : Config 5} (minimizer : TumanovMinimizer X) :
    AffineNoncoplanar X := by
  intro n hn h
  by_contra! hplane
  let u : E3 := ‖n‖⁻¹ • n
  let e : E3 := (northPole : E3)
  have hu : ‖u‖ = 1 := by
    have hnorm := norm_pos_iff.mpr hn
    simp [u, norm_smul, hnorm.ne']
  have he : ‖e‖ = 1 := SphericalGeometry.sphere_norm northPole
  obtain ⟨Q, hQ, _⟩ := SphericalGeometry.exists_orthogonal_map_pair u u e e
    (hu.trans he.symm) (hu.trans he.symm) (by simp [hu, he])
  let Y : Config 5 := fun i => SphericalGeometry.sphereOrthogonal Q (X i)
  have congruent : Congruent X Y := ⟨Q, Equiv.refl _, fun _ => rfl⟩
  have hy : tumanovEnergy Y ≤ 27 / 4 := (energy_eq_of_congruent congruent).symm.trans_le (energy_le minimizer)
  have height : ∀ i, (Y i : E3) 2 = ‖n‖⁻¹ * h := by
    intro i
    calc
      _ = ⟪e, (Y i : E3)⟫_ℝ := by simp [e, PiLp.inner_apply, Fin.sum_univ_three]
      _ = ⟪u, (X i : E3)⟫_ℝ := by rw [← hQ]; exact Q.inner_map_map _ _
      _ = _ := by simp [u, real_inner_smul_left, hplane]
  linarith [planar_energy_ge Y (‖n‖⁻¹ * h) height]

end FivePointEnergy.Tasks.G1.Task_G1_5.Geometry
