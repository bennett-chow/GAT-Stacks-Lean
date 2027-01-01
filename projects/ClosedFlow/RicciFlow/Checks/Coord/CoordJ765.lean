/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1528SliceSmoothingProof
import RicciFlow.Analysis.Manifold.LipschitzApproximation

/-! # Axiom check J765: (CA-GW) split and the copied Lipschitz-approximation modules

`#print axioms` of the public theorems of `Thm1528SliceSmoothingProof.lean` and of the four
copied `RicciFlow/Analysis/Manifold` modules (`LipschitzApproximation`,
`LocalLipschitzApproximation`, `CountableCompactPartition`, `PartitionDerivative`).
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.IsSliceSmoothWithGradientBound.mono
#print axioms RicciFlow.Bamler.Structure.thm1528SliceSmoothingWindow_of_children
#print axioms RicciFlow.Bamler.Structure.realFlattening
#print axioms RicciFlow.Bamler.Structure.thm1528SliceSmoothingWindow_of_core
#print axioms DifferentialGeometry.Geometry.exists_contMDiff_approximation_of_lipschitz
#print axioms DifferentialGeometry.Geometry.exists_local_contMDiff_approximation_of_lipschitz
#print axioms SmoothPartitionOfUnity.exists_countable_compactSupport_subordinate_chartAt
#print axioms SmoothPartitionOfUnity.mfderiv_finsum_mul_eq_centered
#print axioms SmoothPartitionOfUnity.abs_mfderiv_finsum_mul_le
