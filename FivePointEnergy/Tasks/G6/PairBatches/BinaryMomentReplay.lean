module

public import FivePointEnergy.Tasks.G6.PairBatches.OmegaMomentReplay
public import FivePointEnergy.Tasks.G6.RectangularExclusion
import all FivePointEnergy.Tasks.G6.PairBatches.OmegaMomentReplay

/-! Packed replay with independent bisection of the seven chart coordinates. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.PairBatches.BinaryMomentReplay

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

/-- The axis point has one coordinate; the three finite points have two each. -/
def point (a : Fin 7) : Fin 4 := Fin.ofNat 4 ((a.val + 1) / 2)

def vertical (a : Fin 7) : Bool := a.val != 0 && a.val % 2 == 0

def child (b : Block) (a : Fin 7) (upper : Bool) : Block :=
  let i := point a
  replace b i (if vertical a then yHalf (b i) upper else xHalf (b i) upper)

def subBox (b : Block) (path : List (Fin 7 × Bool)) : Block :=
  path.foldl (fun r (a, upper) => child r a upper) b

theorem strictOnBlock_of_split {p : PotentialId} {b : Block} (a : Fin 7)
    (lower : StrictOnBlock p (child b a false)) (upper : StrictOnBlock p (child b a true)) :
    StrictOnBlock p b := by
  intro x hx hd
  have covers : Contains (child b a false) x ∨ Contains (child b a true) x := by
    unfold child
    split
    · rcases in_halfY (hx (point a)) with hl | hr
      · exact Or.inl (in_replace hx hl)
      · exact Or.inr (in_replace hx hr)
    · rcases in_halfX (hx (point a)) with hl | hr
      · exact Or.inl (in_replace hx hl)
      · exact Or.inr (in_replace hx hr)
  rcases covers with h | h
  · exact lower x h hd
  · exact upper x h hd

/-- Coordinate bisection can produce rectangles with unequal side lengths. -/
def acceptLeaf (p : PotentialId) (k : ℕ) (b : Block) : Bool :=
  if 5 ≤ k ∧ k ≤ 8 then RectangularExclusion.check k b
  else OmegaMomentReplay.acceptLeaf p k b

private theorem acceptLeaf_sound {p : PotentialId} {k : ℕ} {b : Block}
    (h : acceptLeaf p k b = true) : StrictOnBlock p b := by
  unfold acceptLeaf at h
  split at h
  · exact RectangularExclusion.sound h
  · exact OmegaMomentReplay.acceptLeaf_sound h

def replayPacked (p : PotentialId) (pending : List Block) (cursor : PackedCursor) : Nat → Bool
  | 0 => pending.isEmpty && cursor.current == 0 && cursor.rest.isEmpty
  | remaining + 1 =>
    match pending, cursor.next with
    | b :: rest, some (opcode, next) =>
      if h : opcode < 7 then
        let a : Fin 7 := ⟨opcode, h⟩
        replayPacked p (child b a false :: child b a true :: rest) next remaining
      else
        (opcode ≤ 14 && acceptLeaf p (opcode - 3) b) &&
          replayPacked p rest next remaining
    | _, _ => false

private theorem replayPacked_sound (p : PotentialId) (n : Nat) :
    ∀ (pending : List Block) (cursor : PackedCursor),
      replayPacked p pending cursor n = true → ∀ b ∈ pending, StrictOnBlock p b := by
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
      | some code =>
        obtain ⟨opcode, next⟩ := code
        simp only [replayPacked, hnext] at h
        split at h
        · rename_i hopcode
          have hall := ih _ _ h
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact strictOnBlock_of_split ⟨opcode, hopcode⟩ (hall _ (by simp)) (hall _ (by simp))
          · exact hall c (by simp [hc])
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨_, hleaf⟩, hrest⟩ := h
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact acceptLeaf_sound hleaf
          · exact ih _ _ hrest c hc

def check (p : PotentialId) (b : Block) (n : Nat) (words : List Nat) : Bool :=
  replayPacked p [b] {rest := words} n

theorem replay_sound (p : PotentialId) (b : Block) (n : Nat) (words : List Nat)
    (h : check p b n words = true) : StrictOnBlock p b :=
  replayPacked_sound p n _ _ h b (List.mem_singleton_self b)

end FivePointEnergy.Tasks.G6.PairBatches.BinaryMomentReplay
