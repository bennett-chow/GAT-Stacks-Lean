/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.StrongTensorTrace
import DifferentialGeometry.Analysis.Spectral.Intrinsic.CompactResolvent

/-!
# Continuous trace of the tensor Duhamel evolution

The natural intermediate Sobolev trace is continuous through both endpoints.
It has the prescribed initial value and is tied pointwise to the time-Sobolev
evolution and almost everywhere to the two-derivative spatial field.
-/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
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
  {g : SmoothRiemannianMetric I M} {r s : ℕ} {a T : ℝ}

/-- The tensor Duhamel evolution has a continuous representative in the
natural trace space on the whole closed time interval, with its actual
initial datum and both canonical spatial identifications. -/
theorem exists_continuous_heat_duhamel_trace
    (hT : 0 < T) (u0 : TensorHs g r s (a + 1))
    (force : timeL2 (TensorHs g r s a) T) :
    ∃ v : ℝ → TensorHs g r s (a + 1), ContinuousOn v (Icc 0 T) ∧ v 0 = u0 ∧
      (∀ t ∈ Icc 0 T, tensorHsInclusion (show a ≤ a + 1 by linarith) (v t) =
        (heatDuhamelEvolution a hT u0 force).toFun t) ∧
      v =ᵐ[timeMeasure T] fun t =>
        tensorHsInclusion (show a + 1 ≤ a + 2 by linarith)
          (heatDuhamelEvolutionField a hT u0 force t) := by
  have hc := tensorResolventL2_isCompactOperator g r s
  obtain ⟨v, hv, hlink, hae⟩ := exists_continuous_strong_tensor_trace hT
    (heatDuhamelEvolution a hT u0 force) (heatDuhamelEvolutionField a hT u0 force)
    (heatDuhamelEvolutionField_toTimeL2 hT hc u0 force)
  refine ⟨v, hv, ?_, hlink, hae⟩
  apply tensorHsInclusion_injective (show a ≤ a + 1 by linarith)
  rw [hlink 0 ⟨le_rfl, hT.le⟩, timeH1.toFun_zero]
  exact heatDuhamelEvolution_trace0 hT u0 force

end RicciFlow.Analysis.Parabolic
