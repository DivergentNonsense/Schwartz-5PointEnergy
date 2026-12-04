module

public import FivePointEnergy.Geometry.TBP
public import FivePointEnergy.Prerequisites.FourPoint
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.Compact

public section

namespace FivePointEnergy

/-- The compact problem used by Tumanov before excluding coincident labels. -/
theorem exists_tumanov_minimizer :
    ∃ X : Config 5, ∀ Y : Config 5, tumanovEnergy X ≤ tumanovEnergy Y := by
  have hcont : Continuous (fun u : ℝ => G 2 u) := (continuous_const.sub continuous_id).pow 2
  have hne : (Set.univ : Set (Config 5)).Nonempty := ⟨tbp, Set.mem_univ _⟩
  obtain ⟨X, _, hX⟩ := isCompact_univ.exists_isMinOn hne (continuous_energy hcont).continuousOn
  refine ⟨X, fun Y => ?_⟩
  have hXY : energy (G 2) X ≤ energy (G 2) Y := hX (Set.mem_univ Y)
  rw [energy_G2_eq_tumanovEnergy, energy_G2_eq_tumanovEnergy] at hXY
  exact le_of_mul_le_mul_left hXY (by norm_num)

theorem tumanovEnergy_tbp : tumanovEnergy tbp = (27 : ℝ) / 4 := by
  have h := energy_G2_eq_tumanovEnergy tbp
  rw [energy_tbp] at h
  norm_num [G] at h
  linarith

/-- The four-point lower bound in Proposition 2.3, in the configuration interface. -/
theorem tumanovEnergy_four_ge (X : Config 4) :
    (8 : ℝ) / 3 ≤ tumanovEnergy X := by
  have h := fourPointInnerEnergy_sq_ge
    (fun i => (X i : E3)) (fun i => SphericalGeometry.sphere_norm (X i))
  convert h using 1
  norm_num [tumanovEnergy, fourPointInnerEnergy, Fin.sum_univ_succ]
  ring

theorem energy_G1_tbp_le (X : Config 5) : energy (G 1) tbp ≤ energy (G 1) X := by
  rw [energy_tbp, energy_G1_eq]
  norm_num [G]
end FivePointEnergy
