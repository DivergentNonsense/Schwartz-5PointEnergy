module

public import FivePointEnergy.TaskStatements.G1
public import FivePointEnergy.Tasks.G1.Task_G1_1
public import FivePointEnergy.Tasks.G1.Task_G1_3.LowerOfRoots
public import FivePointEnergy.Tasks.G1.Task_G1_3.CaseOne

/-! # G1-3: Case 1 sextic and the common lower bound (Schwartz v4, §§4.4–4.5, 4.8)

Delivery for `FivePointEnergy.Tasks.G1.Task_G1_3.proof`, target path
`FivePointEnergy/Tasks/G1/Task_G1_3.lean`.

* `caseOne`: the four simple roots from `CaseOne.fourSimpleRoots`, and the pointwise bound from
  `LowerOfRoots.lowerOfRoots` with the matching conditions of G1-1.
* `lowerOfRoots`: `LowerOfRoots.lowerOfRoots`.
-/

@[expose] public section

namespace FivePointEnergy.Tasks.G1.Task_G1_3

open FivePointEnergy.TaskStatements.G1

/-- G1-3: Case 1 of Lemma 4.6 and the common sign-to-bound argument. -/
theorem proof : FivePointEnergy.TaskStatements.G1.G1_3 where
  caseOne s hs := ⟨CaseOne.fourSimpleRoots s hs,
    LowerOfRoots.lowerOfRoots s _ hs.1 (Task_G1_1.matching_field .low s)
      (CaseOne.fourSimpleRoots s hs)⟩
  lowerOfRoots := LowerOfRoots.lowerOfRoots

end FivePointEnergy.Tasks.G1.Task_G1_3
