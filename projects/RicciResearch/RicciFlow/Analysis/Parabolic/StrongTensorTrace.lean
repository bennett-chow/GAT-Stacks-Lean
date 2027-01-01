/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.HeatEvolution

/-!
# Continuous trace of an arbitrary strong tensor field

The natural intermediate Sobolev trace is continuous through both endpoints.
It is tied pointwise to the time-Sobolev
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
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {r s : ℕ} {a T : ℝ}

/-- Every strong tensor pair has a continuous intermediate Sobolev trace
on the closed interval. Only the relation between its two representatives
is needed; no particular differential equation or construction is assumed. -/
theorem exists_continuous_strong_tensor_trace
    (hT : 0 < T) (u : timeH1 (TensorHs g r s a) T)
    (U : timeL2 (TensorHs g r s (a + 2)) T)
    (hu : timeL2Inclusion (show a ≤ a + 2 by linarith) U = timeH1.toTimeL2 _ T u) :
    ∃ v : ℝ → TensorHs g r s (a + 1), ContinuousOn v (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, tensorHsInclusion (show a ≤ a + 1 by linarith) (v t) = u.toFun t) ∧
      v =ᵐ[timeMeasure T] fun t =>
        tensorHsInclusion (show a + 1 ≤ a + 2 by linarith) (U t) := by
  let x := strongCross U u hu
  have hlink (t : ℝ) (ht : t ∈ Icc 0 T) :
      tensorHsInclusion (show a ≤ a + 1 by linarith) (x.repr t) = u.toFun t := by
    apply TensorHs.ext
    funext i
    rw [tensorHsInclusion_coeff_apply, CrossScaleField.repr_coeff x hT ht]
    rfl
  refine ⟨x.repr, x.continuousOn_repr, hlink, ?_⟩
  filter_upwards [x.ae_coeffFun_eq_hiL2,
    ae_restrict_mem (μ := volume) measurableSet_Icc] with t hcoeff ht
  apply TensorHs.ext
  funext i
  rw [CrossScaleField.repr_coeff x hT ht, tensorHsInclusion_coeff_apply]
  exact hcoeff i

end RicciFlow.Analysis.Parabolic
