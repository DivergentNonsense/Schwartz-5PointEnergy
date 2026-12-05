module

public import FivePointEnergy.Tasks.G6.PairBatches.BinaryMomentReplay
public import FivePointEnergy.Tasks.G6.PairBatches.FlatOmegaReplay
import all FivePointEnergy.Tasks.G6.PairBatches.FlatOmegaReplay

/-! Coordinate bisection with the signed-quintic leaf checks. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.PairBatches.FlatBinaryReplay

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open BinaryMomentReplay (child strictOnBlock_of_split)

def replayPacked (pending : List Block) (cursor : PackedCursor) : Nat → Bool
  | 0 => pending.isEmpty && cursor.current == 0 && cursor.rest.isEmpty
  | remaining + 1 =>
    match pending, cursor.next with
    | b :: rest, some (opcode, next) =>
      if h : opcode < 7 then
        let axis : Fin 7 := ⟨opcode, h⟩
        replayPacked (child b axis false :: child b axis true :: rest) next remaining
      else
        (opcode ≤ 14 && FlatOmegaReplay.acceptLeaf (opcode - 3) b) &&
          replayPacked rest next remaining
    | _, _ => false

private theorem replayPacked_sound (n : Nat) :
    ∀ (pending : List Block) (cursor : PackedCursor),
      replayPacked pending cursor n = true → ∀ b ∈ pending, StrictOnBlock .g5Flat b := by
  induction n with
  | zero =>
    intro pending cursor h
    cases pending with
    | nil => simp
    | cons b rest => simp [replayPacked] at h
  | succ n ih =>
    intro pending cursor h
    cases pending with
    | nil => simp
    | cons b rest =>
      cases hnext : cursor.next with
      | none => simp [replayPacked, hnext] at h
      | some instruction =>
        obtain ⟨opcode, next⟩ := instruction
        simp only [replayPacked, hnext] at h
        split at h
        · rename_i hsplit
          have covered := ih _ _ h
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact strictOnBlock_of_split ⟨opcode, hsplit⟩ (covered _ (by simp)) (covered _ (by simp))
          · exact covered q (by simp [hq])
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨_, hleaf⟩, hrest⟩ := h
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact FlatOmegaReplay.acceptLeaf_sound _ _ hleaf
          · exact ih _ _ hrest q hq

def check (b : Block) (n : Nat) (words : List Nat) : Bool :=
  replayPacked [b] {rest := words} n

theorem replay_sound (b : Block) (n : Nat) (words : List Nat)
    (h : check b n words = true) : StrictOnBlock .g5Flat b :=
  replayPacked_sound n _ _ h b (List.mem_singleton_self b)

end FivePointEnergy.Tasks.G6.PairBatches.FlatBinaryReplay
