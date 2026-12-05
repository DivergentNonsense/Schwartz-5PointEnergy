module

public import FivePointEnergy.Tasks.G1.Task_G1_8
import FivePointEnergy.Geometry.TBP

@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace FivePointEnergy.Tasks.G1.Task_G1_10.Gram

/-- Equal Gram matrices of finite vector families admit one orthogonal transport. -/
theorem orthogonal_transport {n : ℕ} (X Y : Fin n → E3)
    (hG : ∀ i j, ⟪X i,X j⟫_ℝ=⟪Y i,Y j⟫_ℝ) :
    ∃ Q : E3 ≃ₗᵢ[ℝ] E3, ∀ i, Q (X i)=Y i := by
  have hn (i : Fin n) : ‖X i‖=‖Y i‖ := by
    have h := hG i i
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (X i),norm_nonneg (Y i)]
  have aux : ∀ k : ℕ, ∃ Q : E3 ≃ₗᵢ[ℝ] E3, ∀ i, i.val<k → Q (X i)=Y i := by
    intro k
    induction k with
    | zero => exact ⟨LinearIsometryEquiv.refl ℝ E3,fun i hi => by omega⟩
    | succ k ih =>
      obtain ⟨Q,hQ⟩ := ih
      by_cases hk : k<n
      · let j : Fin n := ⟨k,hk⟩
        let R := (ℝ ∙ (Q (X j)-Y j))ᗮ.reflection
        have hR : R (Q (X j))=Y j :=
          Submodule.reflection_sub ((Q.norm_map _).trans (hn j))
        refine ⟨Q.trans R,?_⟩
        intro i hi
        by_cases hik : i.val<k
        · change R (Q (X i))=Y i
          rw [hQ i hik]
          apply Submodule.reflection_mem_subspace_eq_self
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right,inner_sub_left,sub_eq_zero]
          calc
            ⟪Q (X j),Y i⟫_ℝ = ⟪Q (X j),Q (X i)⟫_ℝ := by rw [hQ i hik]
            _ = ⟪X j,X i⟫_ℝ := Q.inner_map_map _ _
            _ = ⟪Y j,Y i⟫_ℝ := hG j i
        · have hij : i=j := Fin.ext (by dsimp [j]; omega)
          subst i
          exact hR
      · exact ⟨Q,fun i hi => hQ i (by have := i.isLt; omega)⟩
  obtain ⟨Q,hQ⟩ := aux n
  exact ⟨Q,fun i => hQ i i.isLt⟩

/-- A labelled Gram comparison recovers the project's orthogonal congruence. -/
theorem congruent_of_gram {n : ℕ} (X Y : Config n) (σ : Equiv.Perm (Fin n))
    (hG : ∀ i j, ⟪(X i : E3),(X j : E3)⟫_ℝ=
      ⟪(Y (σ i) : E3),(Y (σ j) : E3)⟫_ℝ) : Congruent X Y := by
  obtain ⟨Q,hQ⟩ := orthogonal_transport (fun i => (X i : E3))
    (fun i => (Y (σ i) : E3)) hG
  exact ⟨Q,σ,hQ⟩

/-- Inner products in the reference bipyramid follow from its verified chord table. -/
theorem tbp_inner (i j : Fin 5) :
    ⟪(tbp i : E3),(tbp j : E3)⟫_ℝ=(2-tbpChords i j)/2 := by
  have h := tbp_chord_table i j
  unfold chordSq at h
  rw [dist_eq_norm,norm_sub_sq_real] at h
  simp only [SphericalGeometry.sphere_norm,one_pow] at h
  linarith

end FivePointEnergy.Tasks.G1.Task_G1_10.Gram
