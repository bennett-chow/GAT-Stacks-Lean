/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularSliceBilinearMetricJets
import DifferentialGeometry.Geometry.Metric.Pullback.Chart
import DifferentialGeometry.Geometry.Metric.Pullback.Local

/-! # Metric coefficients on an original smooth convergence chart -/
noncomputable section
open Bundle Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor.Tensor0SRiemannian DifferentialGeometry.TensorMetric
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M]

omit [FiniteDimensional ℝ E] in
/-- The coefficients of the original metric in the physical chart equal the bilinear
Gram form of the pulled-back metric in the fixed coordinates on its carrier. -/
theorem closedPhysical_metric_coefficients_in_carrier_coordinates
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (a : M → N) (da : IsLocalDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ a)
    (p : M) {z : V} (hz : z ∈ (extChartAt 𝓘(ℝ, V) p).target) :
    pullbackMetricCoefficients g (a ∘ (extChartAt 𝓘(ℝ, V) p).symm) z =
      chartGramBilin (localPullMetric g a da) p ((extChartAt 𝓘(ℝ, V) p).symm z) := by
  let c := extChartAt 𝓘(ℝ, V) p
  let x := c.symm z
  have hx : x ∈ (chartAt V p).source := by
    simpa only [c,extChartAt_source] using c.map_target hz
  have frame := TangentBundle.symmL_trivializationAt (I := 𝓘(ℝ, V)) (𝕜 := ℝ) hx
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ, c.right_inv hz] at frame
  have diff := (extChartAtPartialDiffeomorph 𝓘(ℝ, V) ∞ p).contMDiffOn_invFun.contMDiffAt
    ((isOpen_extChartAt_target p).mem_nhds hz)
  have dc : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c.symm z := diff.mdifferentiableAt (by simp)
  have chain : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (a ∘ c.symm) z =
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) a x).comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c.symm z) :=
    mfderiv_comp z (da.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) dc
  have inv : (trivializationAt V (TangentSpace 𝓘(ℝ, V)) p).symmL ℝ x =
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c.symm z := frame
  ext v w
  rw [pullbackMetricCoefficients_apply,chartGramBilin_eq_innerJinv]
  simp only [modelInnerAt_apply,chartJinv_apply,ContinuousLinearEquiv.symm_apply_apply,
    localPullMetric_inner]
  change g.inner (a x) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (a ∘ c.symm) z v)
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (a ∘ c.symm) z w) =
    g.inner (a x) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) a x
      ((trivializationAt V (TangentSpace 𝓘(ℝ, V)) p).symmL ℝ x v))
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) a x ((trivializationAt V (TangentSpace 𝓘(ℝ, V)) p).symmL ℝ x w))
  rw [chain,inv]
  rfl

omit [FiniteDimensional ℝ E] in
/-- Smooth comparison of the actual row metrics gives convergence of every derivative
of the coefficients in the fixed physical chart. -/
theorem closedPhysical_metric_coefficients_converge_in_carrier_coordinates [SigmaCompactSpace M]
    (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (a : ℕ → M → N)
    (da : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (a i))
    (g : SmoothRiemannianMetric 𝓘(ℝ, V) M)
    (metric : MetricCInfConvergenceOnCompacts (fun i => localPullMetric (G i) (a i) (da i)) g g)
    (p : M) :
    MapCInfConvergenceOnCompacts (extChartAt 𝓘(ℝ, V) p).target
      (fun i => pullbackMetricCoefficients (G i) (a i ∘ (extChartAt 𝓘(ℝ, V) p).symm))
      (fun z => chartGramBilin g p ((extChartAt 𝓘(ℝ, V) p).symm z)) := by
  apply (closedRegularSlice_bilinear_jets_of_metric_convergence _ _ _ metric p).congr
    (isOpen_extChartAt_target p) _ (fun _ _ => rfl)
  intro i z hz
  exact closedPhysical_metric_coefficients_in_carrier_coordinates (G i) (a i) (da i) p hz

end RicciFlow.VolumeDichotomy
