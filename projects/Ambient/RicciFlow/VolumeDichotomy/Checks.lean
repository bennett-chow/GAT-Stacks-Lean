/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.Proposed
import RicciFlow.VolumeDichotomy.CanonicalLimit

/-! Exact theorem statements and transitive trust footprint for the skeleton. -/
#check RicciFlow.VolumeDichotomy.WeightedStages
#check RicciFlow.VolumeDichotomy.PartitionStage
#check RicciFlow.VolumeDichotomy.FourDimensionalShrinker
#check RicciFlow.VolumeDichotomy.VolumeDichotomyConclusion
#print RicciFlow.VolumeDichotomy.assemble_weighted_stages
#print RicciFlow.VolumeDichotomy.curvature_defect_identity
#print RicciFlow.VolumeDichotomy.curvature_defect_nonpos
#print RicciFlow.VolumeDichotomy.scalar_le_potential
#print RicciFlow.VolumeDichotomy.potential_nonnegative
#print RicciFlow.VolumeDichotomy.quadratic_of_potential_volume_stage
#print axioms RicciFlow.VolumeDichotomy.assemble_weighted_stages
#print axioms RicciFlow.VolumeDichotomy.curvature_defect_identity
#print axioms RicciFlow.VolumeDichotomy.curvature_defect_nonpos
#print axioms RicciFlow.VolumeDichotomy.scalar_le_potential
#print axioms RicciFlow.VolumeDichotomy.potential_nonnegative
#print axioms RicciFlow.VolumeDichotomy.quadratic_of_potential_volume_stage
#check RicciFlow.VolumeDichotomy.LiWangMomentStatement
#check RicciFlow.VolumeDichotomy.CalibrationStatement
#check RicciFlow.VolumeDichotomy.RiemannianLocallyLipschitz
#check RicciFlow.VolumeDichotomy.frozen_horizontal_coefficient
#check RicciFlow.VolumeDichotomy.frozen_horizontal_cancellation_iff
#check RicciFlow.VolumeDichotomy.varying_reaction_residual
#check RicciFlow.VolumeDichotomy.varying_reaction_cancellation_iff
#print axioms RicciFlow.VolumeDichotomy.LiWangMomentStatement
#print axioms RicciFlow.VolumeDichotomy.CalibrationStatement
#print axioms RicciFlow.VolumeDichotomy.frozen_horizontal_coefficient
#print axioms RicciFlow.VolumeDichotomy.frozen_horizontal_cancellation_iff
#print axioms RicciFlow.VolumeDichotomy.varying_reaction_residual
#print axioms RicciFlow.VolumeDichotomy.varying_reaction_cancellation_iff

#print RicciFlow.VolumeDichotomy.ClosedBlowupSource
#print RicciFlow.VolumeDichotomy.CandidateCanonicalLimitWitness
#print RicciFlow.VolumeDichotomy.CandidateVolumeDichotomyStatement
#print axioms RicciFlow.VolumeDichotomy.exists_blowupSlabTail
#print axioms RicciFlow.VolumeDichotomy.ClosedBlowupSource.slabSystem
#print axioms RicciFlow.VolumeDichotomy.CandidateCanonicalLimitWitness
#print axioms RicciFlow.VolumeDichotomy.CandidateVolumeDichotomyStatement
