module

public import FivePointEnergy.Tasks.G6.DiskQuarticReplay
public import FivePointEnergy.Tasks.G6.QuarticDeterminantShape

/-! Replay the mixed quartic bounds while applying the disk projection only if required. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.QuarticFrameReplay

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open QuarticShapeReplay (child strictOnBlock_of_split)

inductive Tree
  | split (axis : Fin 7) (lower upper : Tree)
  | plain (proof : QuarticShapeReplay.Certificate)
  | disk (proof : QuarticShapeReplay.Certificate)
  | determinant (clip : Bool) (frame weight : ℚ)

def detBox (clip : Bool) (b : Block) : Block :=
  OmegaClip.clip (if clip then DiskClip.clip b else b)

def check (b : Block) : Tree → Bool
  | .split a lower upper => check (child b a false) lower && check (child b a true) upper
  | .plain c => QuarticShapeReplay.check b c
  | .disk c => DiskQuarticReplay.check b c
  | .determinant clip f η => QuarticDeterminantShape.check (detBox clip b) f η

theorem sound (b : Block) (c : Tree) (h : check b c = true) : StrictOnBlock .g4 b := by
  induction c generalizing b with
  | split a lower upper ihLower ihUpper =>
    change (check (child b a false) lower && check (child b a true) upper) = true at h
    rw [Bool.and_eq_true] at h
    exact strictOnBlock_of_split a (ihLower (child b a false) h.1) (ihUpper (child b a true) h.2)
  | plain c => exact QuarticShapeReplay.sound b c h
  | disk c => exact DiskQuarticReplay.sound b c h
  | determinant clip f η =>
    cases clip
    · exact OmegaClip.strictOnBlock (QuarticDeterminantShape.sound h)
    · exact DiskClip.strictOnBlock (OmegaClip.strictOnBlock (QuarticDeterminantShape.sound h))

end FivePointEnergy.Tasks.G6.QuarticFrameReplay
