module

public import FivePointEnergy.G6.Checker
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

namespace FivePointEnergy.G6

abbrev Configuration := Fin 4 → ℝ × ℝ

def Rect.Contains (r : Rect) (x : ℝ × ℝ) : Prop :=
  (r.xlo : ℝ) ≤ x.1 ∧ x.1 ≤ (r.xhi : ℝ) ∧
  (r.ylo : ℝ) ≤ x.2 ∧ x.2 ≤ (r.yhi : ℝ)

def Contains (b : Block) (x : Configuration) : Prop :=
  ∀ i, (b i).Contains (x i)

theorem in_halfX {r : Rect} {x : ℝ × ℝ} (h : r.Contains x) :
    (xHalf r false).Contains x ∨ (xHalf r true).Contains x := by
  rcases le_total x.1 (↑((r.xlo + r.xhi) / 2 : ℚ) : ℝ) with hl | hr
  · left
    exact ⟨h.1, hl, h.2.2.1, h.2.2.2⟩
  · right
    exact ⟨hr, h.2.1, h.2.2.1, h.2.2.2⟩

theorem in_halfY {r : Rect} {x : ℝ × ℝ} (h : r.Contains x) :
    (yHalf r false).Contains x ∨ (yHalf r true).Contains x := by
  rcases le_total x.2 (↑((r.ylo + r.yhi) / 2 : ℚ) : ℝ) with hl | hr
  · left
    exact ⟨h.1, h.2.1, h.2.2.1, hl⟩
  · right
    exact ⟨h.1, h.2.1, hr, h.2.2.2⟩

theorem in_replace {b : Block} {x : Configuration} {i : Fin 4} {r : Rect}
    (h : Contains b x) (hi : r.Contains (x i)) : Contains (replace b i r) x := by
  intro j
  by_cases e : j = i
  · subst j
    simpa [replace] using hi
  · simpa [replace, e] using h j

theorem bisect_covers {b : Block} {x : Configuration} (h : Contains b x) :
    Contains (xChild b false) x ∨ Contains (xChild b true) x := by
  rcases in_halfX (h 0) with hl | hr
  · exact .inl (in_replace h hl)
  · exact .inr (in_replace h hr)

theorem quarter_covers {b : Block} {x : Configuration} (i : Fin 4) (h : Contains b x) :
    Contains (xyChild b i false false) x ∨ Contains (xyChild b i true false) x ∨
    Contains (xyChild b i true true) x ∨ Contains (xyChild b i false true) x := by
  rcases in_halfX (h i) with hl | hr
  · rcases in_halfY hl with hs | hn
    · exact .inl (in_replace h hs)
    · exact .inr (.inr (.inr (in_replace h hn)))
  · rcases in_halfY hr with hs | hn
    · exact .inr (.inl (in_replace h hs))
    · exact .inr (.inr (.inl (in_replace h hn)))

theorem subrect_sound {r s : Rect} {x : ℝ × ℝ} (h : subrect r s = true)
    (hx : r.Contains x) : s.Contains x := by
  have hh := of_decide_eq_true h
  exact ⟨le_trans (Rat.cast_le.mpr hh.1) hx.1,
    le_trans hx.2.1 (Rat.cast_le.mpr hh.2.1),
    le_trans (Rat.cast_le.mpr hh.2.2.1) hx.2.2.1,
    le_trans hx.2.2.2 (Rat.cast_le.mpr hh.2.2.2)⟩

theorem special_sound {b : Block} {x : Configuration} (h : inUpsilon b = true)
    (hx : Contains b x) : Contains upsilon x := by
  simp only [inUpsilon, Bool.and_eq_true] at h
  have h0 := subrect_sound h.1.1.1 (hx 0)
  have h1 := subrect_sound h.1.1.2 (hx 1)
  have h2 := subrect_sound h.1.2 (hx 2)
  have h3 := subrect_sound h.2 (hx 3)
  intro i
  obtain ⟨j, hj⟩ := i
  obtain _ | _ | _ | _ | j := j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · omega

def OutsideSpecial (p : Potential) (x : Configuration) : Prop :=
  match p with
  | .g4 => True
  | .g10sharp => ¬ Contains upsilon x

abbrev RealVec := ℝ × ℝ × ℝ

noncomputable def realStereo (p : ℝ × ℝ) : RealVec :=
  let d := 1 + p.1^2 + p.2^2
  (2*p.1/d, 2*p.2/d, 1-2/d)

noncomputable def realPoint (x : Configuration) (i : Fin 5) : RealVec :=
  if h : i.val < 4 then realStereo (x ⟨i.val, h⟩) else (0,0,1)

noncomputable def realPairBase (v w : RealVec) : ℝ :=
  4 - ((v.1 - w.1)^2 + (v.2.1 - w.2.1)^2 + (v.2.2 - w.2.2)^2)

noncomputable def realEnergy (p : Potential) (x : Configuration) : ℝ :=
  (pairs.map fun (i,j) => ((terms p).map fun (k,c) =>
    (c : ℝ) * (realPairBase (realPoint x i) (realPoint x j))^k).sum).sum

def EnergyConclusion (p : Potential) (b : Block) : Prop :=
  ∀ x, Contains b x → OutsideSpecial p x → (target p : ℝ) < realEnergy p x

/-- Covers the closed block. The hypothesis supplies the mathematical correctness of the
numerical energy-leaf rule. Special-region elimination is proved here. -/
theorem covers_of_check (p : Potential)
    (energySound : ∀ b, leafCheck p b = true → EnergyConclusion p b)
    (b : Block) (t : Certificate) (ht : check p b t = true) : EnergyConclusion p b := by
  induction t generalizing b with
  | energy =>
    exact energySound b ht
  | special =>
    cases p with
    | g4 => simp [check] at ht
    | g10sharp =>
      intro x hb hs
      exact (hs (special_sound ht hb)).elim
  | bisect left right ihl ihr =>
    simp only [check, Bool.and_eq_true] at ht
    intro x hb hs
    rcases bisect_covers hb with hl | hr
    · exact ihl _ ht.1 x hl hs
    · exact ihr _ ht.2 x hr hs
  | quarter i sw se ne nw ihsw ihse ihne ihnw =>
    simp only [check, Bool.and_eq_true] at ht
    intro x hb hs
    rcases quarter_covers i hb with hsw | hse | hne | hnw
    · exact ihsw _ ht.1.1.1 x hsw hs
    · exact ihse _ ht.1.1.2 x hse hs
    · exact ihne _ ht.1.2 x hne hs
    · exact ihnw _ ht.2 x hnw hs

end FivePointEnergy.G6



