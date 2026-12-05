module

public import FivePointEnergy.Tasks.G6.Batch
public import FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.PairInterval
import FivePointEnergy.Tasks.G6.Task_G6_2
import FivePointEnergy.Tasks.G5.Task_G5_3

/-! Local preorder replay with a rational tangent test at an energy leaf. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

def rootPath : List (Fin 4) := [0, 0, 2, 2, 0, 2, 0]

def shardRoot : Block := (preliminaryPartition.leafBlock initial rootPath).getD initial

theorem leaf_decoded : preliminaryPartition.leafBlock initial rootPath = some shardRoot := rfl

def subBox (path : List (Fin 4 × Fin 4)) : Block :=
  path.foldl (fun b step =>
    if step.1 = 0 then xChild b (step.2 == 1) else
      xyChild b step.1 (step.2 == 1 || step.2 == 2) (step.2 == 2 || step.2 == 3)) shardRoot

/-- In this batch, opcode 9 checks the rational interval tangent bound for `G₄`. -/
def acceptLeaf (k : ℕ) (b : Block) : Bool :=
  if k = 9 then PairInterval.check b
  else packedLeafCheck (fun _ _ => false) .g4 k b

private theorem acceptLeaf_sound (k : ℕ) (b : Block) (h : acceptLeaf k b = true) :
    StrictOnBlock .g4 b := by
  unfold acceptLeaf at h
  split at h
  · exact PairInterval.sound b h
  · exact Task_G6_4.packedLeafCheck_sound Task_G6_2.proof G5.Task_G5_3.proof
      (fun _ _ hk => Bool.false_ne_true hk |>.elim) h

theorem replay_sound (b : Block) (n : ℕ) (words : List ℕ)
    (h : checkPackedWith acceptLeaf b n words = true) : StrictOnBlock .g4 b :=
  Task_G6_4.replayPacked_sound acceptLeaf_sound n [b] { rest := words }
    h b (List.mem_singleton_self b)

inductive Member where
  | quartic | flatQuintic | sextic | sharp

def Member.potential : Member → PotentialId
  | .quartic => .g4
  | .flatQuintic => .g5Flat
  | .sextic => .g6
  | .sharp => .g10Sharp

def SharedComparison (b : Block) : Prop := ∀ m : Member, StrictOnBlock m.potential b

/-- The energy opcode checks four potentials on the same intervals. The three
region opcodes depend only on the chart box. -/
def sharedLeaf (k : ℕ) (b : Block) : Bool :=
  if k = 9 then PairInterval.checkFour b
  else decide (k = 5 ∨ k = 6 ∨ k = 8) && packedLeafCheck (fun _ _ => false) .g4 k b

private theorem sharedLeaf_sound {k : ℕ} {b : Block} (h : sharedLeaf k b = true) :
    SharedComparison b := by
  unfold sharedLeaf at h
  split at h
  · obtain ⟨h₄, h₅, h₆, h₁₀⟩ := PairInterval.soundFour h
    intro m
    cases m
    · exact h₄
    · exact h₅
    · exact h₆
    · exact h₁₀
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hk, h⟩ := h
    intro m
    apply Task_G6_4.packedLeafCheck_sound Task_G6_2.proof G5.Task_G5_3.proof
      (accept := fun _ _ => false) (fun _ _ hh => Bool.false_ne_true hh |>.elim) (k := k)
    rcases hk with rfl | rfl | rfl <;> exact h

theorem replay_four (b : Block) (n : ℕ) (words : List ℕ)
    (h : checkPackedWith sharedLeaf b n words = true) : SharedComparison b := fun m =>
  Task_G6_4.replayPacked_sound (fun _ _ hh => sharedLeaf_sound hh m)
    n [b] { rest := words } h b (List.mem_singleton_self b)

theorem shared_bisect {b : Block}
    (hl : SharedComparison (xChild b false)) (hr : SharedComparison (xChild b true)) :
    SharedComparison b := fun m => Task_G6_4.strictOnBlock_of_bisect (hl m) (hr m)

theorem shared_quarter {b : Block} (i : Fin 4)
    (hsw : SharedComparison (xyChild b i false false)) (hse : SharedComparison (xyChild b i true false))
    (hne : SharedComparison (xyChild b i true true)) (hnw : SharedComparison (xyChild b i false true)) :
    SharedComparison b := fun m => Task_G6_4.strictOnBlock_of_quarter i (hsw m) (hse m) (hne m) (hnw m)

end FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020
