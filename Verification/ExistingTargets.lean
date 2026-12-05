import FivePointEnergy
import FivePointEnergy.TaskStatements.G5Aggregation
import FivePointEnergy.G6.EnergyLeafSamples
import FivePointEnergy.Tasks.G6.CubicTail
import FivePointEnergy.Tasks.G6.AnalyticBatch
import FivePointEnergy.Tasks.G6.Task_G6_10.CompetitionBox
import FivePointEnergy.Tasks.G4.Task_G4_4.RegionalExponent
import Verification.AxiomAudit

/-! Audit the project's public proofs, checked samples, and conditional assembly results. -/

#audit_axioms
  FivePointEnergy.chordSq_inverseStereo
  FivePointEnergy.chordSq_inverseStereo_northPole
  FivePointEnergy.exists_inverseStereo
  FivePointEnergy.valid_avatar_iff
  FivePointEnergy.energy_congruent
  FivePointEnergy.energy_G1_eq
  FivePointEnergy.energy_tbp
  FivePointEnergy.tbp_valid
  FivePointEnergy.upsilon_subset_omega
  FivePointEnergy.upsilonStar_inter_omega
  FivePointEnergy.upsilon_disjoint_omega0
  FivePointEnergy.upsilon_axisSymmetric_broad
  FivePointEnergy.fourPointInnerEnergy_id_eq
  FivePointEnergy.fourPointInnerEnergy_sq_ge
  FivePointEnergy.fourPointG3_ge
  FivePointEnergy.biquadratic_chord_eq
  FivePointEnergy.tumanovPyramidEnergy_gt
  FivePointEnergy.energy_G2_eq_tumanovEnergy
  FivePointEnergy.exists_tumanov_minimizer
  FivePointEnergy.tumanovEnergy_four_ge
  FivePointEnergy.tumanovEnergy_tbp
  FivePointEnergy.inverseStereo_mem_axisSlicePlane
  FivePointEnergy.inverseStereo_axisSlice_radiusSq
  FivePointEnergy.Contracts.g4_global_strict
  FivePointEnergy.Contracts.strict_of_energyLeaf
  FivePointEnergy.G6.g4_checked
  FivePointEnergy.G6.g10sharp_checked
  FivePointEnergy.G6.g4_of_energy_estimates
  FivePointEnergy.G6.g10sharp_of_energy_estimates
  FivePointEnergy.G6.realEnergy_eq_avatarEnergy
  FivePointEnergy.Contracts.diagonal_region_of_minimizes_on_upsilon
  FivePointEnergy.PositiveDominance.checkNonneg_sound
  FivePointEnergy.PositiveDominance.checkPos_sound
  FivePointEnergy.PositiveDominance.checkPosOnPositiveCube_sound
  FivePointEnergy.PositiveDominance.halfCubeMap_cover
  FivePointEnergy.rpowPointCheck_sound
  FivePointEnergy.rpowRectangleCheck_sound
  FivePointEnergy.logCheck_sound
  FivePointEnergy.logRectangleCheck_sound
  FivePointEnergy.exponentialSum_signChanges_le

  FivePointEnergy.TaskStatements.G5.energyBlockLowerBound_of_hull_and_replacement
  FivePointEnergy.G6.Partition.covers
  FivePointEnergy.G6.Partition.forall_of_shards
  FivePointEnergy.TaskStatements.G6.PotentialId.mixedPotential_eq
  FivePointEnergy.TaskStatements.G6.PotentialId.tbpEnergy_eq
  FivePointEnergy.TaskStatements.G6.calculation_of_comparisons
  FivePointEnergy.TaskStatements.G6.strictOnBlock_of_margin
  FivePointEnergy.TaskStatements.G6.packed_samples_of_accepted_leaves
  FivePointEnergy.TaskStatements.G6.packed_special_sample
  FivePointEnergy.TaskStatements.G6.packed_rejections
  FivePointEnergy.TaskStatements.G6.PackedReplayImplementation.of_sound
  FivePointEnergy.TaskStatements.G6.reference_supplementaryEnergyCushions
  FivePointEnergy.TaskStatements.G6.reference_supplementaryEnergyLeaves
  FivePointEnergy.TaskStatements.G6.sampleG5FlatNegativePair

  FivePointEnergy.Tasks.G6.CubicTail.energy_G3_gt_tbp_of_x
  FivePointEnergy.Tasks.G6.CubicTail.strictOnBlock_g3_of_x
  FivePointEnergy.Tasks.G6.CubicTail.strictOnBlock_g3_extendedInitial
  FivePointEnergy.Tasks.G6.CubicTail.fullDomain_g3_of_ordinary_retained
  FivePointEnergy.Tasks.G6.PairTangent.strictOnBlock_g4_of_x
  FivePointEnergy.Tasks.G6.PairTangent.strictOnBlock_g5Flat_of_x
  FivePointEnergy.Tasks.G6.PairTangent.strictOnBlock_g6_of_x
  FivePointEnergy.Tasks.G6.PairTangent.strictOnBlock_g10Sharp_of_x
  FivePointEnergy.Tasks.G6.PairTangent.strictOnBlock_of_below
  FivePointEnergy.Tasks.G6.AnalyticBatch.comparison_of_packed
  FivePointEnergy.Tasks.G6.AnalyticBatch.checkPacked_sound
  FivePointEnergy.Tasks.G6.Task_G6_10.CompetitionBox.comparison_of_packed
  FivePointEnergy.Tasks.G4.Task_G4_4.CentralExponent.positive
  FivePointEnergy.Tasks.G4.Task_G4_4.RegionalExponent.positive
  FivePointEnergy.Tasks.G4.Task_G4_4.RegionalExponent.positive_swapped
