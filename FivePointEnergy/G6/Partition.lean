module

public import FivePointEnergy.G6.Coverage

@[expose] public section

namespace FivePointEnergy.G6

/-- A fixed tree of shard roots. The direction is part of each internal node. -/
inductive Partition where
  | leaf
  | bisect (left right : Partition)
  | quarter (component : Fin 3) (sw se ne nw : Partition)

def Partition.leafBlock : Partition → Block → List (Fin 4) → Option Block
  | .leaf, b, [] => some b
  | .bisect l r, b, k :: path =>
    if k = 0 then l.leafBlock (xChild b false) path
    else if k = 1 then r.leafBlock (xChild b true) path
    else none
  | .quarter i sw se ne nw, b, k :: path =>
    if k = 0 then sw.leafBlock (xyChild b i.succ false false) path
    else if k = 1 then se.leafBlock (xyChild b i.succ true false) path
    else if k = 2 then ne.leafBlock (xyChild b i.succ true true) path
    else nw.leafBlock (xyChild b i.succ false true) path
  | _, _, _ => none

/-- Every point in the closed mother box belongs to a shard root in the fixed tree. -/
theorem Partition.covers (t : Partition) {b : Block} {x : Configuration}
    (hx : Contains b x) :
    ∃ path child, t.leafBlock b path = some child ∧ Contains child x := by
  induction t generalizing b with
  | leaf => exact ⟨[], b, rfl, hx⟩
  | bisect l r ihl ihr =>
    rcases bisect_covers hx with hl | hr
    · obtain ⟨path, child, hpath, hchild⟩ := ihl hl
      exact ⟨0 :: path, child, by simpa [leafBlock] using hpath, hchild⟩
    · obtain ⟨path, child, hpath, hchild⟩ := ihr hr
      exact ⟨1 :: path, child, by simpa [leafBlock] using hpath, hchild⟩
  | quarter i sw se ne nw ihsw ihse ihne ihnw =>
    rcases quarter_covers i.succ hx with hsw | hse | hne | hnw
    · obtain ⟨path, child, hpath, hchild⟩ := ihsw hsw
      exact ⟨0 :: path, child, by simpa [leafBlock] using hpath, hchild⟩
    · obtain ⟨path, child, hpath, hchild⟩ := ihse hse
      exact ⟨1 :: path, child, by simpa [leafBlock] using hpath, hchild⟩
    · obtain ⟨path, child, hpath, hchild⟩ := ihne hne
      exact ⟨2 :: path, child, by simpa [leafBlock] using hpath, hchild⟩
    · obtain ⟨path, child, hpath, hchild⟩ := ihnw hnw
      exact ⟨3 :: path, child, by simpa [leafBlock] using hpath, hchild⟩

/-- The second closed mother box of the exceptional cubic run (v4 §10.3). -/
def extendedInitial : Block :=
  replace initial 0 (rect 1 2 4 0 0)

def Partition.uniformQuarter (i : Fin 3) (t : Partition) : Partition :=
  .quarter i t t t t

/-- The deterministic predivision in v4 §10.3, through the first boxes with side ≤ 1. -/
def preliminaryPartition : Partition :=
  let twice := fun (i : Fin 3) (t : Partition) => t.uniformQuarter i |>.uniformQuarter i
  let tail := twice 0 (twice 1 (twice 2 .leaf))
  .bisect tail tail

/-- Combining audited shard results preserves closed boundaries. -/
theorem Partition.forall_of_shards (t : Partition) (b : Block) (P : Configuration → Prop)
    (h : ∀ path child, t.leafBlock b path = some child → ∀ x, Contains child x → P x) :
    ∀ x, Contains b x → P x := by
  intro x hx
  obtain ⟨path, child, hchild, hm⟩ := t.covers hx
  exact h path child hchild x hm

end FivePointEnergy.G6
