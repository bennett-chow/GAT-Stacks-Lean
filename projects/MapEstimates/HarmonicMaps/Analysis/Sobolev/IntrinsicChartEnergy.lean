/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.IntrinsicCharts
import HarmonicMaps.Geometry.Riemannian.MetricPairings
import DifferentialGeometry.Analysis.Integration.Measure.ChartIntegral
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Actual Riemannian energy of the retained chart Sobolev map

The original intrinsic energy equals the inverse-metric contraction of the
retained chart derivative. A compact test supported over the certified chart
domain transports its actual metric-volume integral to that domain.

Source: Chapter3 V147, e:energy:intrinsic_chart_energy. Coefficient stationarity
and uniform geometric estimates remain separate obligations.
-/

section
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The retained chart weak gradient gives the original intrinsic energy,
contracted with the inverse chart metric. -/
theorem HasWeakRiemannianGradLp.chartMemW1pWitness_energy
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : M → E}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (α : M) {V : Set Eucl} (hV : IsOpen V) (hVc : IsCompact (closure V))
    (hVs : closure V ⊆ Chart.chartTargetEuclid (I := I) α)
    {z : Eucl} (hz : z ∈ Chart.chartTargetEuclid (I := I) α) :
    let x := (extChartAt I α).symm ((toEuclidean (E := E)).symm z)
    let W := hG.chartMemW1pWitness (by norm_num) hu hGn α hV hVc hVs
    g.inner x (G x) (G x) = ∑ i, ∑ j, chartInvGramMatrix g α x i j *
      W.weakGrad z j * W.weakGrad z i := by
  dsimp only
  have hzE : (toEuclidean (E := E)).symm z ∈ (extChartAt I α).target := by
    obtain ⟨y, hy, rfl⟩ := hz
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hy
  have hx : (extChartAt I α).symm ((toEuclidean (E := E)).symm z) ∈
      (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt I α).map_target hzE
  exact inner_eq_sum_chartInvGram_mul_inner g α hx _ _

omit [I.Boundaryless] in
/-- Compact chart tests integrate the same actual intrinsic energy using the
metric volume density and the retained coordinate Sobolev gradient. -/
private theorem integral_original_chart_energy
    {g : SmoothRiemannianMetric I M} {G : M → E}
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (α : M)
    {φ : M → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ (chartAt H α).source) :
    (∫ x, φ x * g.inner x (G x) (G x) ∂riemannianVolumeMeasure I M g) =
      ∫ z in Chart.chartTargetEuclid (I := I) α,
        let x := (extChartAt I α).symm ((toEuclidean (E := E)).symm z)
        chartDensity g α x * φ x *
          (∑ i, ∑ j, chartInvGramMatrix g α x i j *
            g.inner x (G x) (chartBasisVecFiber (I := I) α j x) *
            g.inner x (G x) (chartBasisVecFiber (I := I) α i x)) := by
  dsimp only
  have he : Integrable (fun x => g.inner x (G x) (G x))
      (riemannianVolumeMeasure I M g) :=
    hGn.integrable_sq.congr (Eventually.of_forall fun x =>
      Real.sq_sqrt (metric_inner_self_nonneg g x (G x)))
  have hF : Integrable (fun x => φ x * g.inner x (G x) (G x))
      (riemannianVolumeMeasure I M g) := by
    simpa only [smul_eq_mul, mul_comm] using
      he.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hφ hφc
  have hFc : HasCompactSupport (fun x => φ x * g.inner x (G x) (G x)) := hφc.mul_right
  have hFs : tsupport (fun x => φ x * g.inner x (G x) (G x)) ⊆
      (chartAt H α).source := tsupport_mul_subset_left.trans hφs
  have hchart := (integrable_riemannianVolumeMeasure_iff_chartLocalMeasure_of_tsupport_subset
    g α hFc (by simpa only [extChartAt_source] using hFs)).mp hF
  rw [integral_riemannianVolumeMeasure_eq_chartDensity_of_tsupport_subset
    g α hFc hFs hchart.aestronglyMeasurable]
  have hmeas : MeasurableEmbedding (toEuclidean (E := E)) :=
    (toEuclidean (E := E)).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hpres : MeasurePreserving (toEuclidean (E := E)) (modelHaar (E := E)) volume :=
    ⟨hmeas.measurable, map_toEuclidean_modelHaar_eq_volume⟩
  have htransport (F : Eucl → ℝ) :
      (∫ z in Chart.chartTargetEuclid (I := I) α, F z) =
        ∫ y in (extChartAt I α).target, F (toEuclidean y) ∂modelHaar (E := E) :=
    hpres.setIntegral_image_emb hmeas F (extChartAt I α).target
  rw [htransport]
  apply setIntegral_congr_fun (measurableSet_extChartAt_target (I := I) α)
  intro y hy
  dsimp only
  rw [ContinuousLinearEquiv.symm_apply_apply]
  have hx : (extChartAt I α).symm y ∈
      (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt I α).map_target hy
  have hid := inner_eq_sum_chartInvGram_mul_inner g α hx
    (G ((extChartAt I α).symm y)) (G ((extChartAt I α).symm y))
  rw [hid]
  ring

/-- A compact test supported over the certified chart domain integrates the
same intrinsic energy using the retained Sobolev gradient and metric density. -/
theorem HasWeakRiemannianGradLp.integral_chartMemW1pWitness_energy
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : M → E}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (α : M) {V : Set Eucl} (hV : IsOpen V) (hVc : IsCompact (closure V))
    (hVs : closure V ⊆ Chart.chartTargetEuclid (I := I) α)
    {φ : M → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ (chartAt H α).source)
    (hφV : ∀ x ∈ tsupport φ, toEuclidean (extChartAt I α x) ∈ V) :
    let W := hG.chartMemW1pWitness (by norm_num) hu hGn α hV hVc hVs
    (∫ x, φ x * g.inner x (G x) (G x) ∂riemannianVolumeMeasure I M g) =
      ∫ z in V,
        let x := (extChartAt I α).symm ((toEuclidean (E := E)).symm z)
        chartDensity g α x * φ x *
          (∑ i, ∑ j, chartInvGramMatrix g α x i j * W.weakGrad z j * W.weakGrad z i) := by
  dsimp only
  rw [integral_original_chart_energy hGn α hφ hφc hφs]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (Chart.chartTargetEuclid_measurableSet (I := I) α) (subset_closure.trans hVs)
  rintro z ⟨hz, hzV⟩
  have hzE : (toEuclidean (E := E)).symm z ∈ (extChartAt I α).target := by
    obtain ⟨y, hy, rfl⟩ := hz
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hy
  have hzero : φ ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hx
    apply hzV
    have h := hφV _ hx
    simpa only [(extChartAt I α).right_inv hzE,
      ContinuousLinearEquiv.apply_symm_apply] using h
  simp only [hzero, mul_zero, zero_mul]

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
end
