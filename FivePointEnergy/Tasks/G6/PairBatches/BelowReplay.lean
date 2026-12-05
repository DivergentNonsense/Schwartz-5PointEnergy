module

public import FivePointEnergy.Tasks.G6.PairBatches.PairReplay
public import FivePointEnergy.Tasks.G6.Regional
import FivePointEnergy.Tasks.G5.Task_G5_3
import FivePointEnergy.Tasks.G6.Task_G6_2

/-! Packed point-pair and region checks below an analytic first-coordinate cutoff. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.PairBatches.BelowReplay

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020

def checkedRoot (root : Block) (cutoff : ℚ) : Block :=
  replace root 0 { root 0 with xhi := min (root 0).xhi cutoff }

def subBox (root : Block) (cutoff : ℚ) (path : List (Fin 4 × Fin 4)) : Block :=
  PairReplay.subBox (checkedRoot root cutoff) path

/-- Opcodes 9 and 10 use the point-pair lower bound and the geometric region tests. -/
def acceptLeaf (p : PotentialId) (k : ℕ) (b : Block) : Bool :=
  if k = 9 then PairInterval.checkPotential p b
  else if k = 10 then Regional.check p b
  else packedLeafCheck (fun _ _ => false) p k b

private theorem acceptLeaf_sound {p : PotentialId} (k : ℕ) (b : Block)
    (h : acceptLeaf p k b = true) : StrictOnBlock p b := by
  unfold acceptLeaf at h
  split at h
  · exact PairInterval.soundPotential p h
  · split at h
    · exact Regional.sound p h
    · exact Task_G6_4.packedLeafCheck_sound Task_G6_2.proof G5.Task_G5_3.proof
        (fun _ _ hk => Bool.false_ne_true hk |>.elim) h

theorem replay_sound (p : PotentialId) (b : Block) (n : ℕ) (words : List ℕ)
    (h : checkPackedWith (acceptLeaf p) b n words = true) : StrictOnBlock p b :=
  Task_G6_4.replayPacked_sound acceptLeaf_sound n [b] { rest := words }
    h b (List.mem_singleton_self b)

/-- Glue the clipped replay box to the closed analytic tail. -/
theorem full_root_sound {p : PotentialId} {root : Block} {cutoff : ℚ}
    (tail : ∀ q : Parameters, (cutoff : ℝ) ≤ q 0 0 →
      energy p.potential tbp < energy p.potential (avatar q))
    (lower : StrictOnBlock p (checkedRoot root cutoff)) : StrictOnBlock p root := by
  intro x hx hd
  by_cases high : (cutoff : ℝ) ≤ (x 0).1
  · exact tail (parametersOf x) high
  · apply lower x _ hd
    apply in_replace hx
    have first := hx 0
    refine ⟨first.1, ?_, first.2.2⟩
    change (x 0).1 ≤ (↑(min (root 0).xhi cutoff) : ℝ)
    rw [Rat.cast_min]
    exact le_min first.2.1 (le_of_not_ge high)

theorem comparison {p : PotentialId} {path : List (Fin 4)} {root : Block} {cutoff : ℚ}
    (decoded : preliminaryPartition.leafBlock initial path = some root)
    (tail : ∀ q : Parameters, (cutoff : ℝ) ≤ q 0 0 →
      energy p.potential tbp < energy p.potential (avatar q))
    (lower : StrictOnBlock p (checkedRoot root cutoff)) : BatchComparison p initial [path] := by
  intro pth hp
  have e : pth = path := List.mem_singleton.mp hp
  subst pth
  exact ⟨root, decoded, full_root_sound tail lower⟩

end FivePointEnergy.Tasks.G6.PairBatches.BelowReplay
