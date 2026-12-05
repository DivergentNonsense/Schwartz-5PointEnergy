import FivePointEnergy.Tasks.G4.Task_G4_4.RegionalExponent
import FivePointEnergy.Tasks.G4.Task_G4_4.UpperExponent
import Verification.AxiomAudit
import Mathlib.Tactic.NormNum

open FivePointEnergy
open FivePointEnergy.TaskStatements.G4
open FivePointEnergy.TaskStatements.Numerics.G4 (BoxResults)
open FivePointEnergy.Tasks.G4.Task_G4_4

/-- This is the common subdomain used by both remaining G4-4 slices. -/
theorem criticalSquare_of_upperSlice (boxes : BoxResults) {s x y : ℝ}
    (hs : s ∈ Set.Icc 13 15) (hx : x ∈ criticalInterval) (hy : y ∈ criticalInterval) :
    0 < theta s x y :=
  CentralExponent.positive (UpperExponent.proof boxes 15 ⟨by norm_num, le_rfl⟩) hs hx hy

#audit_axioms ExponentFaces.positive_of_upper
#audit_axioms ExponentFaces.positive_of_lower
#audit_axioms CentralExponent.positive
#audit_axioms criticalSquare_of_upperSlice


example (boxes : BoxResults) (r : Fin 4) {s x y : ℝ} (hs : s ∈ Set.Icc 13 15)
    (hx : x ∈ Set.Icc (RegionalExponent.xLo r : ℝ) (RegionalExponent.xHi r : ℝ))
    (hy : y ∈ Set.Icc (RegionalExponent.yLo r : ℝ) (RegionalExponent.yHi r : ℝ)) :
    0 < theta s x y :=
  RegionalExponent.positive (UpperExponent.proof boxes 15 ⟨by norm_num, le_rfl⟩) r hs hx hy

#audit_axioms RegionalExponent.positive
#audit_axioms RegionalExponent.positive_swapped
