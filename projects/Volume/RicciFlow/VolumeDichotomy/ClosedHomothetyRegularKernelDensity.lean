/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularSliceActualKernelMeasure
import RicciFlow.VolumeDichotomy.ClosedTangentKernelTransportFromDensePoles
import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling

/-! # Transport of actual two-point kernel densities by regular slice homotheties -/
noncomputable section
open Set Function MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Integral.Measure Bamler Bamler.MetricFlow
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy
attribute [local instance] borelOf
private local instance {A : Type*} [TopologicalSpace A] (U : Opens A) : MeasurableSpace U := borel U
private local instance {A : Type*} [TopologicalSpace A] (U : Opens A) : BorelSpace U := ⟨rfl⟩

/-- A regular dilation of lengths by c scales the volume form by c to the dimension.
The two density-weighted measures agree under the specified diffeomorphism as soon as the
pointwise two-point densities on these very charts have the reciprocal weight. -/
theorem map_weighted_volume_of_regular_homothety
    {n : ℕ} {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) U] [ChartedSpace (EuclideanSpace ℝ (Fin n)) V]
    [IsManifold (𝓡 n) ∞ U] [IsManifold (𝓡 n) ∞ V] [SigmaCompactSpace U] [SigmaCompactSpace V]
    [T2Space U] [T2Space V] (g : SmoothRiemannianMetric (𝓡 n) U)
    (g' : SmoothRiemannianMetric (𝓡 n) V) (D : U ≃ₘ⟮𝓡 n, 𝓡 n⟯ V) {c : ℝ} (hc : 0 < c)
    (metric : Diffeomorph.pullbackMetricCross g' D = scaleMetric (c ^ 2) (sq_pos_of_pos hc) g)
    (a : U → ℝ) (b : V → ℝ) (mb : Measurable b) (weight : ∀ x, a x = c ^ n * b (D x)) :
    ((riemannianVolumeMeasure (𝓡 n) U g).withDensity (fun x => ENNReal.ofReal (a x))).map D =
      (riemannianVolumeMeasure (𝓡 n) V g').withDensity (fun y => ENNReal.ofReal (b y)) := by
  let : BorelSpace U := borelSpace_borelOf _
  let : BorelSpace V := borelSpace_borelOf _
  let m := riemannianVolumeMeasure (𝓡 n) U g
  let m' := riemannianVolumeMeasure (𝓡 n) V g'
  let k := ENNReal.ofReal (c ^ n)
  have vol : k • m = m'.map D.symm := by
    have h := riemannianVolumeMeasure_pullback_cross g' D
    rw [metric,volume_scaleMetric,Real.sqrt_sq hc.le] at h
    simpa only [k,m,m',finrank_euclideanSpace_fin,ENNReal.ofReal_pow hc.le] using h
  have push : (k • m).map D = m' := by
    rw [vol,Measure.map_map D.continuous.measurable D.symm.continuous.measurable,
      show (D : U → V) ∘ D.symm = id from funext D.apply_symm_apply,Measure.map_id]
  let w (x : V) := ENNReal.ofReal (b x)
  have mw : Measurable w := mb.ennreal_ofReal
  have identity : m.withDensity (fun x => ENNReal.ofReal (a x)) =
      (k • m).withDensity (w ∘ D) := by
    have f : (fun x => ENNReal.ofReal (a x)) = k • (w ∘ D) := by
      funext x
      exact (congrArg ENNReal.ofReal (weight x)).trans (ENNReal.ofReal_mul (pow_nonneg hc.le n))
    rw [f,withDensity_smul _ (mw.comp D.continuous.measurable),withDensity_smul_measure]
  change (m.withDensity _).map D = m'.withDensity w
  rw [identity]
  ext B hB
  rw [Measure.map_apply D.continuous.measurable hB,withDensity_apply _ (D.continuous.measurable hB),
    withDensity_apply _ hB,← push,setLIntegral_map hB mw D.continuous.measurable]
  rfl

end RicciFlow.VolumeDichotomy
