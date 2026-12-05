module

public import FivePointEnergy.Tasks.G6.NorthPairs
public import FivePointEnergy.Tasks.G6.RightStrip
public import FivePointEnergy.Tasks.G6.SideSquare
public import FivePointEnergy.Tasks.G6.ReducedCoverage

/-! Whole-box comparisons on the ordinary mother tree and its descendants. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Regional

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6 ReducedCoverage

def check (p : PotentialId) (b : Block) : Bool :=
  RightStrip.check b || NorthPairs.check b || SideSquare.check p b

theorem sound (p : PotentialId) {b : Block} (h : check p b = true) : StrictOnBlock p b := by
  simp only [check, Bool.or_eq_true] at h
  rcases h with (hr | hn) | hs
  · exact RightStrip.sound p hr
  · exact NorthPairs.sound p hn
  · exact SideSquare.sound p hs

/-- Numerical comparisons on the complement suffice to discharge the original task. -/
theorem retained_of_remaining {p : PotentialId} {r : Region}
    (remaining : ∀ path b, preliminaryPartition.leafBlock r.root path = some b →
      r.retains path = true → check p b = false → StrictOnBlock p b) : RetainedComparisons p r := by
  intro path b hd hr
  cases h : check p b with
  | true => exact sound p h
  | false => exact remaining path b hd hr h

end FivePointEnergy.Tasks.G6.Regional
