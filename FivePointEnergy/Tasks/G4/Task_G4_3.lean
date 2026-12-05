module

public import FivePointEnergy.Tasks.G4.Task_G4_3.SpatialBounds

@[expose] public section

namespace FivePointEnergy.Tasks.G4.Task_G4_3

open FivePointEnergy.TaskStatements.G4

/-- C31 and the spatial part of C3 on the registered closed domain. -/
theorem proof : G4_3 := by
  intro s hs x hx y hy
  obtain ⟨hxx, hyy, hxy⟩ := C31.proof s hs x hx y hy
  exact ⟨hxx, hyy, hxy, SpatialBounds.proof s hs x hx y hy⟩

end FivePointEnergy.Tasks.G4.Task_G4_3
