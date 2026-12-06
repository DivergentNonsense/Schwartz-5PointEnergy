module

public import FivePointEnergy.Tasks.G6.DiskClip
public import FivePointEnergy.Tasks.G6.QuarticShapeReplay

/-! Check grouped quartic certificates after refining each closed leaf with the disk bounds. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.DiskQuarticReplay

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open QuarticShapeReplay (child strictOnBlock_of_split)

def check (b : Block) : QuarticShapeReplay.Certificate → Bool
  | .split a lower upper => check (child b a false) lower && check (child b a true) upper
  | leaf => QuarticShapeReplay.check (DiskClip.clip b) leaf

theorem sound (b : Block) (c : QuarticShapeReplay.Certificate) (h : check b c = true) : StrictOnBlock .g4 b := by
  induction c generalizing b with
  | split a lower upper ihLower ihUpper =>
    change (check (child b a false) lower && check (child b a true) upper) = true at h
    rw [Bool.and_eq_true] at h
    exact strictOnBlock_of_split a (ihLower (child b a false) h.1) (ihUpper (child b a true) h.2)
  | exclude k => exact DiskClip.strictOnBlock (QuarticShapeReplay.sound (DiskClip.clip b) (.exclude k) h)
  | empty => exact DiskClip.strictOnBlock (QuarticShapeReplay.sound (DiskClip.clip b) .empty h)
  | cube => exact DiskClip.strictOnBlock (QuarticShapeReplay.sound (DiskClip.clip b) .cube h)
  | regional => exact DiskClip.strictOnBlock (QuarticShapeReplay.sound (DiskClip.clip b) .regional h)
  | shape φ η => exact DiskClip.strictOnBlock (QuarticShapeReplay.sound (DiskClip.clip b) (.shape φ η) h)
  | squarePyramid => exact DiskClip.strictOnBlock (QuarticShapeReplay.sound (DiskClip.clip b) .squarePyramid h)
  | firstMoment t => exact DiskClip.strictOnBlock (QuarticShapeReplay.sound (DiskClip.clip b) (.firstMoment t) h)
  | secondMoment t => exact DiskClip.strictOnBlock (QuarticShapeReplay.sound (DiskClip.clip b) (.secondMoment t) h)

end FivePointEnergy.Tasks.G6.DiskQuarticReplay
