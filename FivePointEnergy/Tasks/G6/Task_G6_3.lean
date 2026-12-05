module

public import FivePointEnergy.Tasks.G6.Task_G6_3.ComponentMeasures
public import FivePointEnergy.Tasks.G6.Task_G6_3.BoxAdmissibility
public import FivePointEnergy.Tasks.G6.Task_G6_3.VertexGeometry
public import FivePointEnergy.Tasks.G6.Task_G6_3.VertexRounding
public import FivePointEnergy.G6.EnergyLeafSamples

public section

namespace FivePointEnergy.Tasks.G6.Task_G6_3

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open ComponentMeasures BoxAdmissibility VertexGeometry VertexRounding ErrorAggregation

private theorem reference_minimum {p : PotentialId} {b : Block} {safety : ℚ}
    (h : referenceLeafCheckWithCushion p b safety = true) (hy : (b 0).yhi = (b 0).ylo) :
    energy p.potential tbp + safety + ((referenceLeafData p b).2 : ℝ) ≤
      (contractBlock b).minVertexEnergy p.potential := by
  apply le_minVertexEnergy_of_pair_bounds b hy
  intro choices hc
  have h' := (Rat.cast_le (K := ℝ)).mpr (referenceVertex_margin_of_check h hc)
  push_cast only [Rat.cast_add] at h'
  rw [referenceTarget_cast] at h'
  simpa only [referenceVertexEnergy, Rat.cast_list_sum, List.map_map, Function.comp_def,
    referencePairEnergy_cast, pairBase, Rat.cast_sub, Rat.cast_ofNat, sub_sub_cancel] using h'

theorem referenceLeaf_sound : EnergyLeafArithmetic referenceLeafCheck := by
  intro p b h
  have h' : referenceLeafCheckWithCushion p b cushion = true := h
  have hadm := admissible_of_referenceLeafCheckWithCushion p b cushion h'
  have hy : (b 0).yhi = (b 0).ylo := by
    have hyl : ((b 0).ylo : ℝ) = 0 := hadm.2.2.1
    have hyh : ((b 0).yhi : ℝ) = 0 := hadm.2.2.2.1
    exact_mod_cast (hyh.trans hyl.symm)
  have hmin := reference_minimum h' hy
  have herr := energyError_le_reference p b (diameter_cast b hy) (delta_cast b hy)
    (fun i => by
      rw [diameter_cast b hy]
      unfold Contracts.Block.diameterSq Contracts.maxOver
      let a : Contracts.Corner := fun _ => false
      have hSup := Finset.le_sup' (fun q : Contracts.Corner × Contracts.Corner =>
        FivePointEnergy.chordSq ((contractBlock b).sphereCorner i q.1)
          ((contractBlock b).sphereCorner i q.2)) (Finset.mem_univ (a,a))
      exact (chordSq_nonneg _ _).trans hSup)
    (fun i => by rw [delta_cast b hy]; exact ComponentMeasures.delta_nonneg _ _)
    (fun i j hi _ => base_bounds b hy i j hi)
  exact ⟨hadm, by linarith⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem reference_g4_sampleLeaves :
    (energyLeafBlocks root4 tree4).all (referenceLeafCheck .g4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem reference_g10_sampleLeaves :
    (energyLeafBlocks root10 tree10).all (referenceLeafCheck .g10Sharp) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem reference_rejectsSubcushion : referenceLeafCheck .g4 nearTbpEnergyBlock = false := by
  decide +kernel

theorem reference_rejectsNonadmissible : referenceLeafCheck .g4 initial = false := by
  decide +kernel

/-- The checked reference program implements the real energy-leaf contract. -/
@[expose] def energyLeafImplementation : EnergyLeafImplementation where
  check := referenceLeafCheck
  sound := referenceLeaf_sound
  acceptsSampleLeaves := ⟨reference_g4_sampleLeaves, reference_g10_sampleLeaves,
    reference_supplementaryEnergyLeaves⟩
  rejectsSubcushion := reference_rejectsSubcushion
  rejectsNonadmissible := reference_rejectsNonadmissible

/-- Registered G6-3 delivery. -/
def proof : EnergyLeafImplementation := energyLeafImplementation

end FivePointEnergy.Tasks.G6.Task_G6_3
