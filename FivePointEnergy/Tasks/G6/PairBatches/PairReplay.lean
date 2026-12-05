module

public import FivePointEnergy.Tasks.G6.Batch
public import FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.PairInterval
import FivePointEnergy.Tasks.G5.Task_G5_3
import FivePointEnergy.Tasks.G6.Task_G6_2

/-! Packed replay with a common pair-interval enclosure for a list of potentials. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.PairBatches.PairReplay

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020

def subBox (root : Block) (path : List (Fin 4 × Fin 4)) : Block :=
  path.foldl (fun b (i, side) =>
    if i = 0 then xChild b (side == 1) else
      xyChild b i (side == 1 || side == 2) (side == 2 || side == 3)) root

def SharedComparison (ps : List PotentialId) (b : Block) : Prop :=
  ∀ p ∈ ps, StrictOnBlock p b

/-- Opcode 9 checks the energy bounds using the same ten pair intervals.
The other supported leaves are the C1 and C2 exclusions. -/
def acceptLeaf (ps : List PotentialId) (k : ℕ) (b : Block) : Bool :=
  if k = 9 then
    let intervals := PairInterval.intervals b
    ps.all fun p => PairInterval.checkBounds p intervals
  else
    decide (4 ≤ k ∧ k ≤ 8) && packedLeafCheck (fun _ _ => false) .g4 k b

private theorem acceptLeaf_sound {ps : List PotentialId} {k : ℕ} {b : Block}
    (h : acceptLeaf ps k b = true) : SharedComparison ps b := by
  unfold acceptLeaf at h
  split at h
  · intro p hp
    exact PairInterval.soundPotential p (List.all_eq_true.mp h p hp)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h₄, h₈⟩, hc⟩ := h
    intro p _
    apply Task_G6_4.packedLeafCheck_sound Task_G6_2.proof G5.Task_G5_3.proof
      (accept := fun _ _ => false) (fun _ _ hh => Bool.false_ne_true hh |>.elim) (k := k)
    interval_cases k <;> exact hc

theorem replay_sound (ps : List PotentialId) (b : Block) (n : ℕ) (words : List ℕ)
    (h : checkPackedWith (acceptLeaf ps) b n words = true) : SharedComparison ps b := fun p hp =>
  Task_G6_4.replayPacked_sound (fun _ _ hk => acceptLeaf_sound hk p hp)
    n [b] { rest := words } h b (List.mem_singleton_self b)

theorem shared_bisect {ps : List PotentialId} {b : Block}
    (hl : SharedComparison ps (xChild b false)) (hr : SharedComparison ps (xChild b true)) :
    SharedComparison ps b := fun p hp => Task_G6_4.strictOnBlock_of_bisect (hl p hp) (hr p hp)

theorem shared_quarter {ps : List PotentialId} {b : Block} (i : Fin 4)
    (hsw : SharedComparison ps (xyChild b i false false))
    (hse : SharedComparison ps (xyChild b i true false))
    (hne : SharedComparison ps (xyChild b i true true))
    (hnw : SharedComparison ps (xyChild b i false true)) :
    SharedComparison ps b := fun p hp =>
  Task_G6_4.strictOnBlock_of_quarter i (hsw p hp) (hse p hp) (hne p hp) (hnw p hp)

end FivePointEnergy.Tasks.G6.PairBatches.PairReplay
