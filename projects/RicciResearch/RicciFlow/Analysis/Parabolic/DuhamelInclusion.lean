/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.Inclusion
import DifferentialGeometry.Analysis.Spectral.Intrinsic.CompactResolvent

/-!
# Duhamel evolution and the intermediate Sobolev space

The first-derivative spatial representative commutes with the same canonical
inclusions as the full second-derivative representative and time derivative.
This supplies the intermediate-order compatibility needed for lower-order
terms in a nonautonomous equation.
-/

noncomputable section
open MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Spectral
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Parabolic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {r s : ℕ} {a b T : ℝ}

/-- Inclusion into a lower Sobolev order commutes with the intermediate
spatial representative of the tensor Duhamel evolution. -/
theorem duhamel_intermediate_field_compLpL_tensorHsInclusion
    (hab : a ≤ b) (hT : 0 < T) (hT1 : T ≤ 1)
    (u0 : TensorHs g r s (b + 2)) (force : timeL2 (TensorHs g r s b) T) :
    (tensorHsInclusion (show a + 1 ≤ b + 1 by linarith)).compLpL 2 (timeMeasure T)
        (maximalRegularityDuhamelSolutionFieldHa1 b hT u0 force) =
      maximalRegularityDuhamelSolutionFieldHa1 a hT
        (tensorHsInclusion (show a + 2 ≤ b + 2 by linarith) u0)
        ((tensorHsInclusion hab).compLpL 2 (timeMeasure T) force) := by
  have hc := tensorResolventL2_isCompactOperator g r s
  apply timeModeCoeff_injective hc
  intro i
  rw [timeModeCoeff_compLpL_tensorHsInclusion,
    maximalRegularityDuhamelSolutionFieldHa1, maximalRegularityDuhamelSolutionFieldHa1,
    timeModeCoeff_add, timeModeCoeff_add,
    maximalRegularityHomogeneousSolutionFieldHa1_timeModeCoeff hT.le,
    maximalRegularityHomogeneousSolutionFieldHa1_timeModeCoeff hT.le,
    maximalRegularitySolutionFieldHa1_timeModeCoeff (h_compact := hc) hT hT1,
    maximalRegularitySolutionFieldHa1_timeModeCoeff (h_compact := hc) hT hT1]
  unfold solutionModeCoeff
  rw [timeModeCoeff_compLpL_tensorHsInclusion]
  rfl

end RicciFlow.Analysis.Parabolic
