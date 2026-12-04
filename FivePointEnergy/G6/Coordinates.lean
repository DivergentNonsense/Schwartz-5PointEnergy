module

public import FivePointEnergy.G6.Coverage
public import FivePointEnergy.Contracts.SevenGroups
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

@[expose] public section

namespace FivePointEnergy.G6

noncomputable def parametersOf (x : Configuration) : Parameters :=
  fun i => plane (x i).1 (x i).2

noncomputable def contractBlock (b : Block) : Contracts.Block where
  lower i := plane (b i).xlo (b i).ylo
  upper i := plane (b i).xhi (b i).yhi

theorem contract_contains_iff (b : Block) (x : Configuration) :
    (contractBlock b).contains (parametersOf x) ↔ Contains b x := by
  constructor
  · intro h i
    exact ⟨(h i 0).1, (h i 0).2, (h i 1).1, (h i 1).2⟩
  · intro h i d
    have hi := h i
    fin_cases d
    · exact ⟨hi.1, hi.2.1⟩
    · exact ⟨hi.2.2.1, hi.2.2.2⟩

def auxiliary : Potential → Contracts.Auxiliary
  | .g4 => .g4
  | .g10sharp => .g10Sharp

private noncomputable def toE3 (v : RealVec) : E3 :=
  SphericalGeometry.vec3 v.1 v.2.1 v.2.2

private theorem toE3_realPoint (x : Configuration) (i : Fin 5) :
    toE3 (realPoint x i) = (avatar (parametersOf x) i : E3) := by
  induction i using Fin.lastCases with
  | last =>
    rw [avatar_last]
    norm_num [toE3, realPoint, Fin.last]
  | cast i =>
    rw [avatar_castSucc, inverseStereo_val, plane_norm_sq]
    simp [realPoint, toE3, realStereo, parametersOf, add_assoc]

private theorem realPairBase_eq (x : Configuration) (i j : Fin 5) :
    realPairBase (realPoint x i) (realPoint x j) =
      4 - FivePointEnergy.chordSq (avatar (parametersOf x) i) (avatar (parametersOf x) j) := by
  unfold FivePointEnergy.chordSq
  rw [dist_eq_norm, ← toE3_realPoint, ← toE3_realPoint,
    SphericalGeometry.norm_sq_coordinates]
  simp [realPairBase, toE3, PiLp.sub_apply, add_assoc]

private theorem terms_eq_potential (p : Potential) (u : ℝ) :
    ((terms p).map fun (k,c) => (c : ℝ)*(4-u)^k).sum = (auxiliary p).potential u := by
  cases p <;> norm_num [terms, auxiliary, Contracts.Auxiliary.potential, G]
  ring

theorem realEnergy_eq_avatarEnergy (p : Potential) (x : Configuration) :
    realEnergy p x = Contracts.avatarEnergy (auxiliary p).potential (parametersOf x) := by
  simp only [realEnergy, realPairBase_eq]
  simp only [Contracts.avatarEnergy, energy]
  let f (i j : Fin 5) := (auxiliary p).potential
    (FivePointEnergy.chordSq (avatar (parametersOf x) i) (avatar (parametersOf x) j))
  change ((pairs.map fun (i,j) => ((terms p).map fun (k,c) => (c : ℝ) *
      (4 - FivePointEnergy.chordSq (avatar (parametersOf x) i) (avatar (parametersOf x) j))^k).sum)).sum =
        ∑ i : Fin 5, ∑ j : Fin 5, if i < j then f i j else 0
  simp only [terms_eq_potential]
  change ((pairs.map fun (i,j) => f i j)).sum = _
  have hpair (g : Fin 5 → Fin 5 → ℝ) : (pairs.map fun (i,j) => g i j).sum =
      ∑ i : Fin 5, ∑ j : Fin 5, if i < j then g i j else 0 := by
    simp only [pairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Fin.sum_univ_succ]
    norm_num [Fin.lt_def]
    abel
  exact hpair f

theorem EnergyConclusion.avatar {p : Potential} {b : Block} (h : EnergyConclusion p b)
    (x : Configuration) (hb : Contains b x) (hs : OutsideSpecial p x) :
    (target p : ℝ) <
      Contracts.avatarEnergy (auxiliary p).potential (parametersOf x) := by
  rw [← realEnergy_eq_avatarEnergy]
  exact h x hb hs

end FivePointEnergy.G6

