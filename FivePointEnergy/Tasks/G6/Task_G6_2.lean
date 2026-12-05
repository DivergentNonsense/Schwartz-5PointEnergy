module

public import FivePointEnergy.TaskStatements.G6
public import FivePointEnergy.Tasks.G6.Task_G6_2.Omega00
public import FivePointEnergy.Tasks.G6.Task_G6_2.OmegaExclusion
public import FivePointEnergy.Tasks.G6.Task_G6_2.Upsilon

/-! # G6-2: the exact region leaves (Schwartz v4, §10.2)

Delivery for `FivePointEnergy.Tasks.G6.Task_G6_2.proof`, target path
`FivePointEnergy/Tasks/G6/Task_G6_2.lean`.

`TaskStatements.G6.RegionLeafRules` collects the four region rules of the production checker.

* C1 (`Omega00`): a box inside the rational box `Ω₀₀` lies in the local cube `Ω₀`.
* C2 (`OmegaExclusion`): tests A–D exclude an almost acceptable box from `Ω*`.
* C3♯ (`Upsilon`): on `Ω`, a box inside the starred rectangle product lies in `Υ`.
* C3♯♯ (`Upsilon`): a box strictly separated from the starred product misses `Υ`.

The two competing-region rules follow erratum S26-010.
-/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Task_G6_2

/-- G6-2: the region rules C1, C2, C3♯ and C3♯♯ with their closed-boundary conventions. -/
theorem proof : FivePointEnergy.TaskStatements.G6.RegionLeafRules :=
  ⟨Omega00.omega00_sound, OmegaExclusion.omegaExclusion_sound,
    Upsilon.upsilonInclusion_sound, Upsilon.upsilonExclusion_sound⟩

end FivePointEnergy.Tasks.G6.Task_G6_2
