module

public import FivePointEnergy.Tasks.G6.GroupedOppositeBound
public import FivePointEnergy.Tasks.G6.FlatBipyramidBound
public import FivePointEnergy.Tasks.G6.LocalNormalForm.FlatShapeBox
public import FivePointEnergy.Tasks.G6.TightFlatFrame
import all FivePointEnergy.Tasks.G6.TightFrameReplay
public import FivePointEnergy.Tasks.G6.DiskClip
public import FivePointEnergy.Tasks.G6.PairBatches.BinaryMomentReplay
public import FivePointEnergy.Tasks.G6.RectangularExclusion

/-! Grouped and tight-frame certificates for the signed quintic. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.FlatGroupedReplay

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6 PairBatches

inductive Bound
  | exclude (code : ℕ)
  | shape (φ η : ℚ)
  | bipyramid
  | empty
  | firstMoment (contact : ℚ)
  | secondMoment (contact : ℚ)
  | grouped (p q adjacent : ℚ)

def Bound.check (b : Block) : Bound → Bool
  | .exclude k => RectangularExclusion.check k b
  | .shape φ η => LocalNormalForm.FlatShape.checkShapeBox b φ η
  | .bipyramid => decide (Batches.g4_root0_0022020.PairInterval.tbpQ .g5Flat < FlatBipyramidBound.lower b)
  | .empty => TightFrameReplay.empty b
  | .firstMoment t => TightPairMoments.checkAt .first .g5Flat b t
  | .secondMoment t => TightFlatFrame.check b t
  | .grouped p q a => GroupedOppositeBound.check .g5Flat b p q a

private theorem bound_sound (b : Block) (c : Bound) (h : c.check b = true) : StrictOnBlock .g5Flat b := by
  cases c with
  | exclude => exact RectangularExclusion.sound h
  | shape => exact LocalNormalForm.FlatShape.checkShapeBox_sound h
  | bipyramid => exact FlatBipyramidBound.sound h
  | empty => exact TightFrameReplay.empty_sound h
  | firstMoment => exact TightPairMoments.soundAt .first .g5Flat h
  | secondMoment => exact TightFlatFrame.sound h
  | grouped => exact GroupedOppositeBound.sound .g5Flat h

inductive Certificate
  | split (axis : Fin 7) (lower upper : Certificate)
  | leaf (disk : Bool) (bound : Bound)

def check (b : Block) : Certificate → Bool
  | .split a l r => check (BinaryMomentReplay.child b a false) l &&
      check (BinaryMomentReplay.child b a true) r
  | .leaf disk c => c.check (OmegaClip.clip (if disk then DiskClip.clip b else b))

theorem sound (b : Block) (c : Certificate) (h : check b c = true) : StrictOnBlock .g5Flat b := by
  induction c generalizing b with
  | split a l r ihl ihr =>
    simp only [check, Bool.and_eq_true] at h
    exact BinaryMomentReplay.strictOnBlock_of_split a (ihl _ h.1) (ihr _ h.2)
  | leaf disk c =>
    cases disk
    · exact OmegaClip.strictOnBlock (bound_sound _ _ h)
    · exact DiskClip.strictOnBlock (OmegaClip.strictOnBlock (bound_sound _ _ h))

end FivePointEnergy.Tasks.G6.FlatGroupedReplay
