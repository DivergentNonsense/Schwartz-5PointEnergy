module

public import FivePointEnergy.TaskStatements.G1
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An orthogonal eigenbasis of the second moment of a stationary configuration
provides the diagonal coordinates in Tumanov's equilibrium equation. -/

noncomputable section

open scoped BigOperators InnerProductSpace

namespace FivePointEnergy.Tasks.G1.Task_G1_5.Diagonal

open FivePointEnergy.TaskStatements.G1

private def covariance (X : Config 5) : E3 →ₗ[ℝ] E3 :=
  ∑ i : Fin 5, (InnerProductSpace.rankOne ℝ (X i : E3) (X i : E3)).toLinearMap

private theorem covariance_apply (X : Config 5) (v : E3) :
    covariance X v = ∑ i : Fin 5, ⟪(X i : E3), v⟫_ℝ • (X i : E3) := by
  simp [covariance]

private theorem covariance_symmetric (X : Config 5) : (covariance X).IsSymmetric := by
  intro u v
  simp only [covariance_apply, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm (X i : E3) u, mul_comm]

private theorem covariance_balance (X : Config 5) (hS : TaskStatements.G1.Stationary X)
    (i : Fin 5) :
    covariance X (X i : E3) + (∑ j : Fin 5, (X j : E3)) = alpha X i • (X i : E3) := by
  have expand (j : Fin 5) :
      let b := ⟪(X i : E3), (X j : E3)⟫_ℝ
      (1 + b) • ((X j : E3) - b • (X i : E3)) =
        (⟪(X j : E3), (X i : E3)⟫_ℝ • (X j : E3) + (X j : E3)) -
          (b + b ^ 2) • (X i : E3) := by
    dsimp only
    rw [smul_sub, smul_smul, add_smul (1 : ℝ), one_smul,
      ← real_inner_comm (X i : E3) (X j : E3)]
    rw [add_comm (X j : E3), show ∀ b : ℝ, (1 + b) * b = b + b ^ 2 from fun b => by ring]
  have h := hS i
  simp only [expand, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← covariance_apply,
    ← Finset.sum_smul] at h
  simpa only [alpha, Finset.sum_add_distrib] using sub_eq_zero.mp h

private def rotate (Q : E3 ≃ₗᵢ[ℝ] E3) (X : Config 5) : Config 5 :=
  fun i => SphericalGeometry.sphereOrthogonal Q (X i)

private theorem rotate_congruent (Q : E3 ≃ₗᵢ[ℝ] E3) (X : Config 5) :
    Congruent X (rotate Q X) :=
  ⟨Q, Equiv.refl _, fun _ => rfl⟩

private theorem rotate_noncoplanar (Q : E3 ≃ₗᵢ[ℝ] E3) {X : Config 5}
    (h : AffineNoncoplanar X) : AffineNoncoplanar (rotate Q X) := by
  intro n hn c
  have hn' : Q.symm n ≠ 0 := fun hz => hn (Q.symm.injective (by simpa using hz))
  obtain ⟨i, hi⟩ := h (Q.symm n) hn' c
  refine ⟨i, ?_⟩
  have he := Q.inner_map_map (Q.symm n) (X i : E3)
  simp only [LinearIsometryEquiv.apply_symm_apply] at he
  change ⟪n, Q (X i : E3)⟫_ℝ ≠ c
  rwa [he]

private theorem rotate_stationary (Q : E3 ≃ₗᵢ[ℝ] E3) {X : Config 5}
    (h : TaskStatements.G1.Stationary X) : TaskStatements.G1.Stationary (rotate Q X) := by
  intro i
  have hi := congrArg (fun v : E3 => Q v) (h i)
  simpa only [rotate, SphericalGeometry.coe_sphereOrthogonal, LinearIsometryEquiv.inner_map_map,
    map_sum, map_smul, map_sub, map_zero] using hi

/-- Rotate to the covariance eigenbasis and read the stationary equation in those coordinates. -/
public theorem exists_equilibrium (X : Config 5) (hV : Valid X) (hP : AffineNoncoplanar X)
    (hS : TaskStatements.G1.Stationary X) :
    ∃ Y : Config 5, Congruent X Y ∧ Valid Y ∧ AffineNoncoplanar Y ∧
      TaskStatements.G1.Stationary Y ∧ ∃ lam : Fin 3 → ℝ, DiagonalEquilibrium Y lam := by
  classical
  have hDim : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  let symmetric := covariance_symmetric X
  let B := symmetric.eigenvectorBasis hDim
  let lam := symmetric.eigenvalues hDim
  let Y := rotate B.repr X
  have hb (i : Fin 5) (k : Fin 3) : (Y i : E3) k = ⟪B k, (X i : E3)⟫_ℝ :=
    B.repr_apply_apply _ _
  have eig (k : Fin 3) : covariance X (B k) = lam k • B k := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using symmetric.apply_eigenvectorBasis hDim k
  have columns (k l : Fin 3) :
      (∑ i : Fin 5, (Y i : E3) k * (Y i : E3) l) = if k = l then lam k else 0 := by
    calc
      _ = ⟪B l, covariance X (B k)⟫_ℝ := by
        simp only [hb, covariance_apply, inner_sum, real_inner_smul_right]
        apply Finset.sum_congr rfl
        intro i _
        rw [real_inner_comm (B k)]
      _ = _ := by
        rw [eig, real_inner_smul_right, orthonormal_iff_ite.mp B.orthonormal]
        by_cases e : k = l
        · subst l; simp
        · simp [e, Ne.symm e]
  have hC : Congruent X Y := rotate_congruent _ _
  have hYP : AffineNoncoplanar Y := rotate_noncoplanar _ hP
  refine ⟨Y, hC, (valid_congruent hC).mp hV, hYP, rotate_stationary _ hS, lam, ?_, columns, ?_⟩
  · intro k
    have hdiag := columns k k
    simp only [ite_true] at hdiag
    obtain ⟨i, hi⟩ := hP (B k) (B.orthonormal.ne_zero k) 0
    rw [← hdiag]
    refine Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, ?_⟩
    rw [hb]
    exact mul_self_pos.mpr hi
  · intro i k
    have balance := congrArg (fun u : E3 => ⟪B k, u⟫_ℝ) (covariance_balance X hS i)
    have hcov : ⟪B k, covariance X (X i : E3)⟫_ℝ = lam k * (Y i : E3) k := by
      rw [← symmetric (B k) (X i : E3), eig, real_inner_smul_left, hb]
    have hα : alpha X i = alpha Y i := by
      simp [alpha, Y, rotate]
    simp only [inner_add_right, inner_sum, real_inner_smul_right, hcov, hα, ← hb] at balance
    rw [centroidCoordinate, sub_mul]
    linarith only [balance]

end FivePointEnergy.Tasks.G1.Task_G1_5.Diagonal
