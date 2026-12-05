module

public import FivePointEnergy.Tasks.G6.NorthPairs
public import FivePointEnergy.Tasks.G6.RightStrip
public import FivePointEnergy.Tasks.G6.SideSquare
public import FivePointEnergy.Tasks.G6.CommonSide
public import FivePointEnergy.Tasks.G6.HemisphereBox
public import FivePointEnergy.Tasks.G6.HemisphereEnergy
public import FivePointEnergy.Tasks.G6.ReducedCoverage

/-! Whole-box comparisons on the ordinary mother tree and its descendants. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Regional

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6 ReducedCoverage

def check (_p : PotentialId) (b : Block) : Bool :=
  RightStrip.check b || NorthPairs.check b || CommonSide.check b || HemisphereBox.check b

theorem sound (p : PotentialId) {b : Block} (h : check p b = true) : StrictOnBlock p b := by
  simp only [check, Bool.or_eq_true] at h
  rcases h with ((hr | hn) | hs) | hh
  · exact RightStrip.sound p hr
  · exact NorthPairs.sound p hn
  · exact CommonSide.sound p hs
  · intro x hx hd
    obtain ⟨k, hk⟩ := HemisphereBox.coordinates hh hx hd
    exact HemisphereEnergy.energy_gt p _ k hk

/-- The entire upper ordinary region, including its zero-ordinate face. -/
theorem ordinaryUpper (p : PotentialId) : StrictOnBlock p Region.ordinaryUpper.box :=
  sound p (show check .g4 Region.ordinaryUpper.box = true by decide +kernel)

/-- Numerical comparisons on the complement suffice to discharge the original task. -/
theorem retained_of_remaining {p : PotentialId} {r : Region}
    (remaining : ∀ path b, preliminaryPartition.leafBlock r.root path = some b →
      r.retains path = true → check p b = false → StrictOnBlock p b) : RetainedComparisons p r := by
  intro path b hd hr
  cases h : check p b with
  | true => exact sound p h
  | false => exact remaining path b hd hr h

/-- After closing A and B−, use the hemisphere theorem on B+ and the cubic
tail on both extended regions. -/
theorem fullDomain_of_two_blocks (p : PotentialId)
    (near : StrictOnBlock p Region.near.box)
    (lower : StrictOnBlock p Region.ordinaryLower.box) : FullDomainComparison p := by
  apply fullDomain_of_blocks p
  intro r hr
  cases r with
  | near => exact near
  | ordinaryLower => exact lower
  | ordinaryUpper => exact ordinaryUpper p
  | extendedLower | extendedUpper =>
    rcases hr with h | rfl
    · cases h
    · exact PairTangent.strictOnBlock_g3_of_x (by norm_num [Region.box, extendedInitial, replace, rect])

end FivePointEnergy.Tasks.G6.Regional
