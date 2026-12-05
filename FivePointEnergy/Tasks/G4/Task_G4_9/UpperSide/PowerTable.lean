module

public import FivePointEnergy.Tasks.G4.Task_G4_9.UpperSide.PowerTable.Part0
public import FivePointEnergy.Tasks.G4.Task_G4_9.UpperSide.PowerTable.Part1
public import FivePointEnergy.Tasks.G4.Task_G4_9.UpperSide.PowerTable.Part2
public import FivePointEnergy.Tasks.G4.Task_G4_9.UpperSide.PowerTable.Part3
public import FivePointEnergy.Tasks.G4.Task_G4_9.UpperSide.PowerTable.Part4
public import FivePointEnergy.Tasks.G4.Task_G4_9.UpperSide.PowerTable.Part5
public import FivePointEnergy.Tasks.G4.Task_G4_9.UpperSide.PowerTable.Part6
public import FivePointEnergy.Tasks.G4.Task_G4_9.UpperSide.PowerTable.Part7
public import FivePointEnergy.Tasks.G4.Task_G4_9.UpperSide.PowerTable.Part8
public import FivePointEnergy.Tasks.G4.Task_G4_9.UpperSide.PowerTable.Part9
public import FivePointEnergy.Tasks.G4.Task_G4_9.UpperSide.PowerTable.Part10
public import FivePointEnergy.Tasks.G4.Task_G4_9.UpperSide.PowerTable.Part11
public import FivePointEnergy.Tasks.G4.Task_G4_9.UpperSide.PowerTable.Part12
public import FivePointEnergy.Tasks.G4.Task_G4_9.UpperSide.PowerTable.Part13
public import FivePointEnergy.Tasks.G4.Task_G4_9.UpperSide.PowerTable.Part14
public import FivePointEnergy.Tasks.G4.Task_G4_9.UpperSide.PowerTable.Part15
public import FivePointEnergy.Tasks.G4.Task_G4_9.UpperSide.PowerTable.Part16
public import FivePointEnergy.Tasks.G4.Task_G4_9.UpperSide.PowerTable.Part17
public import FivePointEnergy.Tasks.G4.Task_G4_9.UpperSide.PowerTable.Part18
public import FivePointEnergy.Tasks.G4.Task_G4_9.UpperSide.PowerTable.Part19
public import FivePointEnergy.Tasks.G4.Task_G4_9.UpperSide.PowerTable.Part20
public import FivePointEnergy.Tasks.G4.Task_G4_9.UpperSide.PowerTable.Part21
public import FivePointEnergy.Tasks.G4.Task_G4_9.UpperSide.PowerTable.Part22
public import FivePointEnergy.Tasks.G4.Task_G4_9.UpperSide.PowerTable.Part23
public import FivePointEnergy.Tasks.G4.Task_G4_9.UpperSide.PowerTable.Part24

/-! Generated shared power enclosures for all directly certified quadrants. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G4.Task_G4_9.UpperSide.Certificate.SharedPowers

open FivePointEnergy.Tasks.G4.Task_G4_4.UpperExponent.Certificate

def powers : PowerTable := Part0.rows ++ Part1.rows ++ Part2.rows ++ Part3.rows ++ Part4.rows ++ Part5.rows ++ Part6.rows ++ Part7.rows ++ Part8.rows ++ Part9.rows ++ Part10.rows ++ Part11.rows ++ Part12.rows ++ Part13.rows ++ Part14.rows ++ Part15.rows ++ Part16.rows ++ Part17.rows ++ Part18.rows ++ Part19.rows ++ Part20.rows ++ Part21.rows ++ Part22.rows ++ Part23.rows ++ Part24.rows

theorem checked : powers.check = true := by
  simp only [powers, PowerTable.check, Array.toList_append, List.all_append]
  change (Part0.rows.check && Part1.rows.check && Part2.rows.check && Part3.rows.check && Part4.rows.check && Part5.rows.check && Part6.rows.check && Part7.rows.check && Part8.rows.check && Part9.rows.check && Part10.rows.check && Part11.rows.check && Part12.rows.check && Part13.rows.check && Part14.rows.check && Part15.rows.check && Part16.rows.check && Part17.rows.check && Part18.rows.check && Part19.rows.check && Part20.rows.check && Part21.rows.check && Part22.rows.check && Part23.rows.check && Part24.rows.check) = true
  simp only [Part0.checked, Part1.checked, Part2.checked, Part3.checked, Part4.checked, Part5.checked, Part6.checked, Part7.checked, Part8.checked, Part9.checked, Part10.checked, Part11.checked, Part12.checked, Part13.checked, Part14.checked, Part15.checked, Part16.checked, Part17.checked, Part18.checked, Part19.checked, Part20.checked, Part21.checked, Part22.checked, Part23.checked, Part24.checked, Bool.true_and]

end FivePointEnergy.Tasks.G4.Task_G4_9.UpperSide.Certificate.SharedPowers
