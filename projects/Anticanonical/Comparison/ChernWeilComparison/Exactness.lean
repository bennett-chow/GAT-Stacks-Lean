/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import IndexTheory.DeRham.DeRhamTheorem
import IndexTheory.SpinCIndex.Applications.IntegralRealSmoothComparison4
import IndexTheory.Topology.DeRhamClass
import DifferentialGeometry.Tensor.Exterior.Exact

/-! # Exactness from a degree-two coefficient comparison

This is the last cohomological implication for Calabi–Yau. A bundle-specific
theorem must supply the identification of the given integral class with the
normalized curvature form. Here that identification is an explicit hypothesis.
-/

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.DifferentialForm IndexTheory.DeRham
open IndexTheory.SpinCIndex.IntegralRealSmoothComparison4
open scoped Manifold ContDiff TensorProduct

namespace RicciFlow.ChernWeil

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]

/-- A closed two-form representing the real image of an integral class is
exact precisely when that image vanishes. Applied to the normalized Ricci
form this permits torsion of the integral first Chern class. -/
theorem realImage_eq_zero_iff_isExact_of_represents
    (c : integralSingularCohomology 2 M)
    (α : (exteriorDerivativeLinearMap (IM := I) (M := M) 2).ker)
    (h : integralRealSmoothMap I ((1 : ℝ) ⊗ₜ[ℤ] c) = deRhamHom 2 (closedFormToDeRham 2 α)) :
    integralRealSmoothMap I ((1 : ℝ) ⊗ₜ[ℤ] c) = 0 ↔ isExact (α : DifferentialForm I M 2) := by
  rw [h, ← map_zero (deRhamHom (I := I) (M := M) 2),
    (deRhamTheorem I 2).1.eq_iff, ← map_zero (closedFormToDeRham (I := I) (M := M) 2),
    closedFormToDeRham_eq_iff 1]
  simp [isExact]

end RicciFlow.ChernWeil
