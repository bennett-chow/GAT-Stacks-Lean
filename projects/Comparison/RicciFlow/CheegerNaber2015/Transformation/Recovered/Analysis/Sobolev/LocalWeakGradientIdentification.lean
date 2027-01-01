/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.ChartWeakGradientIdentification
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.SmoothGradientChart

/-! Actual weak-gradient components of locally smooth representatives. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "V" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- On each relatively compact coordinate domain, an actual finite-energy weak
gradient agrees almost everywhere with the gradient of a locally smooth
representative of the same function. -/
theorem HasWeakRiemannianGradLp.ae_eq_gradFun_on_chart
    {g : SmoothRiemannianMetric I M} {u f : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (huf : u =ᵐ[riemannianVolumeMeasure I M g] f)
    {U : Set M} (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f U)
    (a : M) {Ω : Set V} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩT : closure Ω ⊆ Chart.chartTargetEuclid (I := I) a)
    (hΩU : ∀ y ∈ Ω, (extChartAt I a).symm ((toEuclidean (E := E)).symm y) ∈ U) :
    G =ᵐ[(riemannianVolumeMeasure I M g).restrict
      ((chartAt H a).source ∩ (fun x => toEuclidean (E := E) (extChartAt I a x)) ⁻¹' Ω)]
      gradFun g f := by
  have hΩs := subset_closure.trans hΩT
  have hraw : ContDiffOn ℝ 1 (Chart.chartPushedRaw I a f) Ω := by
    have hh : ContDiffOn ℝ 1
        (fun y : V => f ((extChartAt I a).symm ((toEuclidean (E := E)).symm y))) Ω :=
      (hf.comp (((DifferentialGeometry.Analysis.Laplacian.MetricExtension.contMDiffOn_chart_symm
        a).of_le (by simp)).mono hΩs) hΩU).contDiffOn
    apply hh.congr
    intro y hy
    exact Chart.chartPushedRaw_apply_of_mem a f (hΩs hy)
  have hcomp (i : Fin (Module.finrank ℝ E)) :=
    hG.chart_gradient_ae_eq_classical hu hGn huf a hΩ hΩc hΩT hraw i
  have hall := ae_all_iff.mpr hcomp
  have hpull := ae_chart_of_ae_local_compact g a hΩ hΩc hΩT hall
  let W := (chartAt H a).source ∩
    (fun x => toEuclidean (E := E) (extChartAt I a x)) ⁻¹' Ω
  have hW : IsOpen W := by
    have hc : ContinuousOn (fun x => toEuclidean (E := E) (extChartAt I a x))
        (chartAt H a).source := (toEuclidean (E := E)).continuous.comp_continuousOn (by
      simpa only [extChartAt_source] using continuousOn_extChartAt (I := I) a)
    exact hc.isOpen_inter_preimage (chartAt H a).open_source hΩ
  filter_upwards [hpull, ae_restrict_mem hW.measurableSet] with x hx hxW
  have hxS : x ∈ (extChartAt I a).source := by simpa only [extChartAt_source] using hxW.1
  have hxU : x ∈ U := by
    have hh := hΩU _ hxW.2
    rwa [ContinuousLinearEquiv.symm_apply_apply, (extChartAt I a).left_inv hxS] at hh
  have hxB : x ∈ (trivializationAt E (TangentSpace I) a).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hxW.1
  have hpair (i : Fin (Module.finrank ℝ E)) :
      g.inner x (G x) (chartBasisVecFiber (I := I) a i x) =
        g.inner x (gradFun g f x) (chartBasisVecFiber (I := I) a i x) := by
    have hi := hx i
    rw [Chart.chartPushedRaw_apply_of_mem a _ (hΩs hxW.2),
      ContinuousLinearEquiv.symm_apply_apply, (extChartAt I a).left_inv hxS] at hi
    rw [inner_gradFun_chart_basis_eq_fderiv g a
      ((hf.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp)) hxW.1]
    exact hi
  have hlin : (g.inner x (G x)).toLinearMap = (g.inner x (gradFun g f x)).toLinearMap := by
    apply (chartBasisFamily (I := I) a hxB).ext
    intro i
    simpa only [ContinuousLinearMap.coe_coe, chartBasisFamily_apply] using hpair i
  apply metricFlatLinear_injective g x
  ext v
  exact congrArg (fun L : TangentSpace I x →ₗ[ℝ] ℝ => L v) hlin
end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
