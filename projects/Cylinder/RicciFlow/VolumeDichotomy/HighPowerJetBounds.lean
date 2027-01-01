/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.UniformCylinderScalarEstimates
import RicciFlow.VolumeDichotomy.CanonicalChartDerivativeBounds
import RicciFlow.VolumeDichotomy.RankOneScalarLaplacian
import DifferentialGeometry.Geometry.Curvature.ScalarGradientNorm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.TowerBridge

/-! # Uniform intrinsic curvature derivative bounds on the scalar-scale end -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.MetricFlow Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal NNReal Matrix.Norms.Frobenius
open DifferentialGeometry.Geometry.Connection
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Proposition 2.1 on the scalar-scale end, expressed using the intrinsic norms of the
metric Sg. One pair of cutoffs and the same family of constants works for all orders. -/
theorem uniform_normalized_curvature_jets_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ Cj : ℕ → ℝ, (∀ j, 0 < Cj j) ∧
      ∀ᶠ v in scalarScaleEnd (fun v : ScalarSectionalFrame g f => f v.center)
        (fun v => metricScalarAt g v.center),
        ∀ j, curvDerivNorm j (scaleMetric _ v.scalar_pos g) v.center ≤ Cj j := by
  obtain ⟨_, F, ρ, _, C, Cj, _, hF, hρ, _, _, hCj, _, h⟩ :=
    curvature_at_scalar_scale_of_zero_avr hn hdim hzero κ hcompare hreg hexclude
  refine ⟨Cj, hCj, ?_⟩
  obtain ⟨hf, hq⟩ := (tendsto_scalarScaleEnd_iff (z := id)
    (f := fun v : ScalarSectionalFrame g f => f v.center)
    (S := fun v => metricScalarAt g v.center)).mp tendsto_id
  filter_upwards [hf.eventually_ge_atTop F, hq.eventually (gt_mem_nhds hρ)] with v hv hr
  change F ≤ f v.center at hv
  change metricScalarAt g v.center / f v.center < ρ at hr
  have h₀ := h 0 v.center zero_lt_one
  have href : canonicalReferencePoint hn 0 v.center = v.center := by
    rw [canonicalReferencePoint, canonicalFlowParameter_zero, canonicalFlowMap_zero]
    rfl
  rw [href] at h₀
  have hpt := h₀ hv ((div_lt_iff₀ (hF.trans_le hv)).mp hr).le
  have hjet := scaled_curvature_bounds_of_canonical hn v.scalar_pos
    (s := 0) v.scalar_pos v.center Cj C (by simpa only [zero_div] using hpt.2.2.1)
    (by simpa only [zero_div] using hpt.2.2.2)
  simpa [localSignScaledMetric, scalarCanonicalMetric, canonicalMetricFamily_zero,
    metricScalarAt_scaleMetric, v.scalar_pos.ne'] using hjet.1

end RicciFlow.VolumeDichotomy
