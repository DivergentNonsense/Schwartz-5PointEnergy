module

public import FivePointEnergy.G6.Checker

@[expose] public section

namespace FivePointEnergy.G6

structure PackedCursor where
  current : Nat := 0
  slots : Nat := 0
  rest : List Nat

def PackedCursor.next (cursor : PackedCursor) : Option (Nat × PackedCursor) :=
  match cursor.slots with
  | 0 =>
      match cursor.rest with
      | word :: rest =>
          if cursor.current = 0 && word < 16^16 then
            some (word % 16, ⟨word / 16, 15, rest⟩)
          else none
      | [] => none
  | slots + 1 => some (cursor.current % 16, { cursor with
        current := cursor.current / 16, slots := slots })

def pushQuarter (b : Block) (i : Fin 4) (pending : List Block) : List Block :=
  xyChild b i false false :: xyChild b i true false ::
    xyChild b i true true :: xyChild b i false true :: pending

def replayPacked (acceptLeaf : Nat → Block → Bool)
    (pending : List Block) (cursor : PackedCursor) : Nat → Bool
  | 0 => pending.isEmpty && cursor.current == 0 && cursor.rest.isEmpty
  | remaining + 1 =>
      match pending, cursor.next with
      | b :: rest, some (opcode, next) =>
          match opcode with
          | 0 => replayPacked acceptLeaf (xChild b false :: xChild b true :: rest) next remaining
          | 1 => replayPacked acceptLeaf (pushQuarter b 1 rest) next remaining
          | 2 => replayPacked acceptLeaf (pushQuarter b 2 rest) next remaining
          | 3 => replayPacked acceptLeaf (pushQuarter b 3 rest) next remaining
          | k => (k ≤ 11 && acceptLeaf k b) && replayPacked acceptLeaf rest next remaining
      | _, _ => false

/-- Replay one closed subtree, with sixteen low-nibble-first instructions per word. -/
def checkPackedWith (acceptLeaf : Nat → Block → Bool) (root : Block)
    (count : Nat) (words : List Nat) : Bool :=
  replayPacked acceptLeaf [root] { rest := words } count

/-- The fixed packed sequence for the G4 sample in `Checker`. -/
def packedSampleG4 : List Nat := [0xBBBBBBB23]

/-- The fixed packed sequence for the sharp G10 sample in `Checker`. -/
def packedSampleG10Sharp : List Nat := [0xBBBB1BBBB1992]

end FivePointEnergy.G6
