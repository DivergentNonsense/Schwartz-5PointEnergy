module

public import FivePointEnergy.Tasks.G6.LocalNormalForm.ShapeBox
public import FivePointEnergy.Tasks.G6.SquarePyramidBound
public import FivePointEnergy.Tasks.G6.TightFrameReplay

/-! Binary subdivision for closed quartic boxes with grouped energy leaves. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.QuarticShapeReplay

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

def point (a : Fin 7) : Fin 4 := Fin.ofNat 4 ((a.val + 1) / 2)

def vertical (a : Fin 7) : Bool := a.val != 0 && a.val % 2 == 0

def child (b : Block) (a : Fin 7) (upper : Bool) : Block :=
  let i := point a
  replace b i (if vertical a then yHalf (b i) upper else xHalf (b i) upper)

def subBox (b : Block) (path : List (Fin 7 × Bool)) : Block :=
  path.foldl (fun r (a, upper) => child r a upper) b

theorem strictOnBlock_of_split {b : Block} (a : Fin 7)
    (lower : StrictOnBlock .g4 (child b a false)) (upper : StrictOnBlock .g4 (child b a true)) :
    StrictOnBlock .g4 b := by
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

inductive Certificate
  | split (axis : Fin 7) (lower upper : Certificate)
  | exclude (code : ℕ)
  | empty
  | cube
  | regional
  | shape (φ η : ℚ)
  | squarePyramid
  | firstMoment (t : ℚ)
  | secondMoment (t : ℚ)

def empty (b : Block) : Bool :=
  decide (∃ i : Fin 4, (b i).xhi < (b i).xlo ∨ (b i).yhi < (b i).ylo)

private theorem empty_sound {b : Block} (h : empty b = true) : StrictOnBlock .g4 b := by
  obtain ⟨i, hi⟩ := of_decide_eq_true h
  intro x hx _
  obtain ⟨hx₀, hx₁, hy₀, hy₁⟩ := hx i
  rcases hi with hi | hi
  · exact False.elim ((Rat.cast_lt.mpr hi).not_ge (hx₀.trans hx₁))
  · exact False.elim ((Rat.cast_lt.mpr hi).not_ge (hy₀.trans hy₁))

def check (b : Block) : Certificate → Bool
  | .split a l r => check (child b a false) l && check (child b a true) r
  | .exclude k => RectangularExclusion.check k (OmegaClip.clip b)
  | .empty => empty (OmegaClip.clip b)
  | .cube => LocalNormalForm.checkAnalyticCube .g4 (OmegaClip.clip b)
  | .regional => Regional.check .g4 (OmegaClip.clip b)
  | .shape φ η => LocalNormalForm.checkShapeBox (OmegaClip.clip b) φ η
  | .squarePyramid => SquarePyramidBound.check (OmegaClip.clip b)
  | .firstMoment t => TightPairMoments.checkAt .first .g4 (OmegaClip.clip b) t
  | .secondMoment t => TightFrameReplay.checkAt .g4 (OmegaClip.clip b) t

theorem sound (b : Block) (c : Certificate) (h : check b c = true) : StrictOnBlock .g4 b := by
  induction c generalizing b with
  | split a l r hl hr =>
    simp only [check, Bool.and_eq_true] at h
    exact strictOnBlock_of_split a (hl _ h.1) (hr _ h.2)
  | exclude => exact OmegaClip.strictOnBlock (RectangularExclusion.sound h)
  | empty => exact OmegaClip.strictOnBlock (empty_sound h)
  | cube => exact OmegaClip.strictOnBlock (LocalNormalForm.checkAnalyticCube_sound h)
  | regional => exact OmegaClip.strictOnBlock (Regional.sound .g4 h)
  | shape => exact OmegaClip.strictOnBlock (LocalNormalForm.checkShapeBox_sound h)
  | squarePyramid => exact OmegaClip.strictOnBlock (SquarePyramidBound.sound h)
  | firstMoment => exact OmegaClip.strictOnBlock (TightPairMoments.soundAt .first .g4 h)
  | secondMoment => exact OmegaClip.strictOnBlock (TightFrameReplay.soundAt .g4 h)

end FivePointEnergy.Tasks.G6.QuarticShapeReplay
