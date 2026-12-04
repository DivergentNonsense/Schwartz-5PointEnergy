module

public import FivePointEnergy.TaskStatements.G6
import Mathlib.Tactic.NormNum

public section

namespace FivePointEnergy.TaskStatements.G6

open FivePointEnergy.G6

-- These exact dyadic fixtures were selected using the domains in Schwartz v4 §10.5.
-- Check them with the signed potentials and the error formula in §§8.2 and 10.2.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Each new sample passes with additional positive room above the standard cushion. -/
theorem reference_supplementaryEnergyCushions :
    referenceLeafCheckWithCushion .g3 sampleG3EnergyBox (cushion + 21) = true ∧
    referenceLeafCheckWithCushion .g5Flat sampleG5FlatG6EnergyBox (cushion + 75) = true ∧
    referenceLeafCheckWithCushion .g6 sampleG5FlatG6EnergyBox (cushion + 240) = true ∧
    referenceLeafCheckWithCushion .g10SharpSharp sampleG10SharpSharpEnergyBox
      (cushion + 612) = true := by
  decide +kernel

/-- The stronger checked bounds imply the four standard checker results. -/
theorem reference_supplementaryEnergyLeaves :
    SupplementaryEnergyLeavesAccepted referenceLeafCheck := by
  have hc := reference_supplementaryEnergyCushions
  exact ⟨referenceLeafCheck_of_cushion_le (by norm_num) hc.1,
    referenceLeafCheck_of_cushion_le (by norm_num) hc.2.1,
    referenceLeafCheck_of_cushion_le (by norm_num) hc.2.2.1,
    referenceLeafCheck_of_cushion_le (by norm_num) hc.2.2.2⟩

/-- The southwest vertices of components 0 and 2 give a negative signed pair energy. -/
theorem sampleG5FlatNegativePair :
    referencePairEnergy .g5Flat (positiveTerms .g5Flat)
      (pairBase (getVertex sampleG5FlatG6EnergyBox (fun _ => 0) 0)
        (getVertex sampleG5FlatG6EnergyBox (fun _ => 0) 2)) < 0 := by
  decide +kernel

end FivePointEnergy.TaskStatements.G6
