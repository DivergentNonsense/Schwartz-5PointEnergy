module

public import FivePointEnergy.Contracts.SevenGroups
public import FivePointEnergy.Geometry.TBP

public section

namespace FivePointEnergy
namespace Contracts

set_option maxHeartbeats 1000000 in
/-- The first auxiliary global comparison assembled from the G0, G2, and G6 interfaces. -/
theorem g4_global_strict
    (containment : Containment) (loc : LocalStrict .g4) (calcResult : Calculation)
    (X : Config 5) (hX : Valid X) (hnot : ¬ Congruent X tbp) :
    energy (Auxiliary.potential .g4) tbp < energy (Auxiliary.potential .g4) X := by
  by_contra! h
  obtain ⟨p, hp, hcongruent⟩ := containment .g4 X hX h
  have hpne : p ≠ fromCoordinates tbpCenter := by
    intro heq
    apply hnot
    rw [heq, avatar_tbpCenter] at hcongruent
    exact hcongruent
  have hE := energy_congruent (Auxiliary.potential .g4) hcongruent
  have hstrict : energy (Auxiliary.potential .g4) tbp <
      avatarEnergy (Auxiliary.potential .g4) p := by
    by_cases hloc : p ∈ omega0
    · exact loc p hloc hpne
    · exact calcResult .g4 p ⟨hp, hloc⟩
  change energy (Auxiliary.potential .g4) tbp < energy (Auxiliary.potential .g4) (avatar p) at hstrict
  rw [← hE] at hstrict
  exact (not_lt_of_ge h) hstrict

end Contracts
end FivePointEnergy
