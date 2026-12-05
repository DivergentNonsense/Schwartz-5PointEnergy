module
public import FivePointEnergy.Tasks.G1.Task_G1_10.Gram
import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section
namespace FivePointEnergy.Tasks.G1.Task_G1_10.Labels

def extend (τ : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 5) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr τ (Equiv.refl (Fin 2))).trans finSumFinEquiv)

@[simp] theorem extend_first (τ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    extend τ (Fin.castAdd 2 i)=Fin.castAdd 2 (τ i) := by
  have h : (finSumFinEquiv : Fin 3 ⊕ Fin 2 ≃ Fin 5).symm (Fin.castAdd 2 i)=Sum.inl i :=
    (finSumFinEquiv : Fin 3 ⊕ Fin 2 ≃ Fin 5).symm_apply_apply (Sum.inl i)
  simp only [extend,Equiv.trans_apply]
  rw [h]
  rfl

@[simp] theorem extend_three (τ : Equiv.Perm (Fin 3)) : extend τ 3=3 := by
  change extend τ (Fin.natAdd 3 (0 : Fin 2))=Fin.natAdd 3 (0 : Fin 2)
  simp only [extend,Equiv.trans_apply]
  rfl

@[simp] theorem extend_four (τ : Equiv.Perm (Fin 3)) : extend τ 4=4 := by
  change extend τ (Fin.natAdd 3 (1 : Fin 2))=Fin.natAdd 3 (1 : Fin 2)
  simp only [extend,Equiv.trans_apply]
  rfl

end FivePointEnergy.Tasks.G1.Task_G1_10.Labels
