/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.NoncompactWeakPoissonRegularity
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactChartAe
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.ChartGeometricLaplacian

/-! Local manifold smooth representatives of an actual weak Poisson solution. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Laplacian.MetricExtension DeGiorgi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "V" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The same finite-energy intrinsic weak solution admits local smooth
representatives satisfying the actual geometric Poisson equation. -/
theorem HasWeakRiemannianGradLp.exists_local_smooth_poisson
    [NeZero (Module.finrank ℝ E)]
    {g : SmoothRiemannianMetric I M} {u F : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (hF : MemLp F 2 (riemannianVolumeMeasure I M g))
    {D : Set M} (hD : IsOpen D) (hFs : ContMDiffOn I 𝓘(ℝ) ∞ F D)
    (hweak : ∀ f : compactlySupportedSmoothFunctions I M,
      tsupport (f.val : M → ℝ) ⊆ D →
      (∫ x, g.inner x (G x) (gradFun g f.val x) ∂riemannianVolumeMeasure I M g) =
        ∫ x, F x * f.val x ∂riemannianVolumeMeasure I M g)
    {x : M} (hx : x ∈ D) :
    ∃ (U : Set M) (w : M → ℝ), IsOpen U ∧ x ∈ U ∧ U ⊆ D ∧
      ContMDiffOn I 𝓘(ℝ) ∞ w U ∧ w =ᵐ[(riemannianVolumeMeasure I M g).restrict U] u ∧
      ∀ z ∈ U, laplacian (Connection.LeviCivita g) g w z = -F z := by
  let e := toEuclidean (E := E)
  let y := e (extChartAt I x x)
  let W := Chart.chartTargetEuclid (I := I) x ∩
    (fun z : V => (extChartAt I x).symm (e.symm z)) ⁻¹' D
  have hW : IsOpen W :=
    (Laplacian.MetricExtension.contMDiffOn_chart_symm x).continuousOn.isOpen_inter_preimage
      (Chart.chartTargetEuclid_isOpen x) hD
  have hxS : x ∈ (extChartAt I x).source := mem_extChartAt_source x
  have hyT : y ∈ Chart.chartTargetEuclid (I := I) x :=
    ⟨extChartAt I x x, (extChartAt I x).map_source hxS, rfl⟩
  have hyW : y ∈ W := by
    refine ⟨hyT, ?_⟩
    change (extChartAt I x).symm (e.symm (e (extChartAt I x x))) ∈ D
    rw [e.symm_apply_apply, (extChartAt I x).left_inv hxS]
    exact hx
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.mp hW y hyW
  let Ω := Metric.ball y (r / 2)
  have hΩ : IsOpen Ω := Metric.isOpen_ball
  have hΩc : IsCompact (closure Ω) := by
    rw [closure_ball y (half_pos hr).ne']
    exact isCompact_closedBall _ _
  have hΩW : closure Ω ⊆ W := by
    rw [closure_ball y (half_pos hr).ne']
    exact (Metric.closedBall_subset_ball (by linarith : r / 2 < r)).trans hrW
  have hΩT : closure Ω ⊆ Chart.chartTargetEuclid (I := I) x :=
    hΩW.trans inter_subset_left
  have hΩs := subset_closure.trans hΩT
  have hΩD : ∀ z ∈ Ω, (extChartAt I x).symm (e.symm z) ∈ D :=
    fun z hz => (hΩW (subset_closure hz)).2
  obtain ⟨v, hv, huv, _, hclassical⟩ :=
    hG.exists_smooth_chart_poisson hu hGn hF hFs hweak x hΩ hΩc hΩT hΩD
  let U := (chartAt H x).source ∩ (fun z => e (extChartAt I x z)) ⁻¹' Ω
  let w : M → ℝ := fun z => v (e (extChartAt I x z))
  have hU : IsOpen U := by
    have hc : ContinuousOn (fun z => e (extChartAt I x z)) (chartAt H x).source :=
      e.continuous.comp_continuousOn (by
        simpa only [extChartAt_source] using continuousOn_extChartAt (I := I) x)
    exact hc.isOpen_inter_preimage (chartAt H x).open_source hΩ
  have hxU : x ∈ U := ⟨mem_chart_source H x,
    Metric.mem_ball_self (half_pos hr)⟩
  have hUD : U ⊆ D := by
    intro z hz
    have hh := hΩD (e (extChartAt I x z)) hz.2
    rw [e.symm_apply_apply, (extChartAt I x).left_inv (by
      simpa only [extChartAt_source] using hz.1)] at hh
    exact hh
  have hw : ContMDiffOn I 𝓘(ℝ) ∞ w U := by
    intro z hz
    have hvz := (hv.contDiffAt (hΩ.mem_nhds hz.2)).contMDiffAt
    have he : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e (extChartAt I x z) :=
      e.contDiff.contMDiff.contMDiffAt
    exact (hvz.comp z (he.comp z (contMDiffAt_extChartAt' hz.1))).contMDiffWithinAt
  have hraw (q : M → ℝ) (z : M) (hz : z ∈ U) :
      Chart.chartPushedRaw I x q (e (extChartAt I x z)) = q z := by
    rw [Chart.chartPushedRaw_apply_of_mem x q (hΩs hz.2), e.symm_apply_apply,
      (extChartAt I x).left_inv (by simpa only [extChartAt_source] using hz.1)]
  have hwu : w =ᵐ[(riemannianVolumeMeasure I M g).restrict U] u := by
    have ha := ae_chart_of_ae_local_compact g x hΩ hΩc hΩT huv
    filter_upwards [ha, ae_restrict_mem hU.measurableSet] with z hz hzU
    exact (by rw [hraw u z hzU] at hz; exact hz.symm)
  refine ⟨U, w, hU, hxU, hUD, hw, hwu, ?_⟩
  intro z hz
  rw [laplacian_chart_comp_eq_flux g x hΩ hΩs hv
    (by simpa only [extChartAt_source] using hz.1) hz.2, hclassical _ hz.2, hraw F z hz]
  have hρ : densityOnEuclid g x (e (extChartAt I x z)) ≠ 0 := by
    apply ne_of_gt
    exact densityOnEuclid_pos g x (hΩs hz.2)
  change -(densityOnEuclid g x (e (extChartAt I x z)) * F z) /
    densityOnEuclid g x (e (extChartAt I x z)) = -F z
  field_simp
end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
