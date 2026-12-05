module

public import FivePointEnergy.Tasks.G4.Task_G4_4.LowerExponent.PowerTable.Part0
public import FivePointEnergy.Tasks.G4.Task_G4_4.LowerExponent.PowerTable.Part1
public import FivePointEnergy.Tasks.G4.Task_G4_4.LowerExponent.PowerTable.Part2

/-! Generated shared power enclosures for all directly certified quadrants. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G4.Task_G4_4.LowerExponent.Certificate.SharedPowers

open FivePointEnergy.Tasks.G4.Task_G4_4.UpperExponent.Certificate

def powers : PowerTable := Part0.rows ++ Part1.rows ++ Part2.rows

theorem checked : powers.check = true := by
  simp only [powers, PowerTable.check, Array.toList_append, List.all_append]
  change (Part0.rows.check && Part1.rows.check && Part2.rows.check) = true
  simp only [Part0.checked, Part1.checked, Part2.checked, Bool.true_and]

end FivePointEnergy.Tasks.G4.Task_G4_4.LowerExponent.Certificate.SharedPowers
