/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.LocalWeakGradientIdentification
import Mathlib.Topology.Compactness.Lindelof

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

/-- An actual finite-energy intrinsic weak gradient agrees almost everywhere
on an open set with the classical gradient of its C1 representative. The
ambient manifold may be noncompact. -/
theorem HasWeakRiemannianGradLp.ae_eq_gradFun_on_open
    {g : SmoothRiemannianMetric I M} {u f : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (huf : u =ᵐ[riemannianVolumeMeasure I M g] f)
    {U : Set M} (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f U) :
    G =ᵐ[(riemannianVolumeMeasure I M g).restrict U] gradFun g f := by
  let μ := riemannianVolumeMeasure I M g
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hlocal : ∀ x ∈ U, ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      G =ᵐ[μ.restrict W] gradFun g f := by
    intro x hx
    let e := toEuclidean (E := E)
    let y := e (extChartAt I x x)
    let V₀ := Chart.chartTargetEuclid (I := I) x ∩
      (fun z : V => (extChartAt I x).symm (e.symm z)) ⁻¹' U
    have hV₀ : IsOpen V₀ :=
      (DifferentialGeometry.Analysis.Laplacian.MetricExtension.contMDiffOn_chart_symm
        x).continuousOn.isOpen_inter_preimage (Chart.chartTargetEuclid_isOpen x) hU
    have hxS : x ∈ (extChartAt I x).source := mem_extChartAt_source x
    have hyT : y ∈ Chart.chartTargetEuclid (I := I) x :=
      ⟨extChartAt I x x, (extChartAt I x).map_source hxS, rfl⟩
    have hyV : y ∈ V₀ := by
      refine ⟨hyT, ?_⟩
      change (extChartAt I x).symm (e.symm (e (extChartAt I x x))) ∈ U
      rw [e.symm_apply_apply, (extChartAt I x).left_inv hxS]
      exact hx
    obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hV₀ y hyV
    let Ω := Metric.ball y (r / 2)
    have hΩ : IsOpen Ω := Metric.isOpen_ball
    have hΩc : IsCompact (closure Ω) := by
      rw [closure_ball y (half_pos hr).ne']
      exact isCompact_closedBall _ _
    have hΩV : closure Ω ⊆ V₀ := by
      rw [closure_ball y (half_pos hr).ne']
      exact (Metric.closedBall_subset_ball (by linarith : r / 2 < r)).trans hrV
    have hΩT : closure Ω ⊆ Chart.chartTargetEuclid (I := I) x :=
      hΩV.trans inter_subset_left
    have hΩU : ∀ z ∈ Ω, (extChartAt I x).symm (e.symm z) ∈ U :=
      fun z hz => (hΩV (subset_closure hz)).2
    let W := (chartAt H x).source ∩ (fun z => e (extChartAt I x z)) ⁻¹' Ω
    have hW : IsOpen W := by
      have hc : ContinuousOn (fun z => e (extChartAt I x z)) (chartAt H x).source :=
        e.continuous.comp_continuousOn (by
          simpa only [extChartAt_source] using continuousOn_extChartAt (I := I) x)
      exact hc.isOpen_inter_preimage (chartAt H x).open_source hΩ
    have hxW : x ∈ W := ⟨mem_chart_source H x, Metric.mem_ball_self (half_pos hr)⟩
    have hWU : W ⊆ U := by
      intro z hz
      have hh := hΩU (e (extChartAt I x z)) hz.2
      rw [e.symm_apply_apply, (extChartAt I x).left_inv (by
        simpa only [extChartAt_source] using hz.1)] at hh
      exact hh
    exact ⟨W, hW, hxW, hWU,
      hG.ae_eq_gradFun_on_chart hu hGn huf hU hf x hΩ hΩc hΩT hΩU⟩
  choose W hW hxW hWU hae using fun x : U => hlocal x x.property
  have hcover : U ⊆ ⋃ x : U, W x := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxW _⟩
  obtain ⟨T, hT, hTU⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover
    W hW hcover
  have hall : G =ᵐ[μ.restrict (⋃ x ∈ T, W x)] gradFun g f :=
    (ae_restrict_biUnion_iff W hT _).mpr fun x _ => hae x
  exact ae_restrict_of_ae_restrict_of_subset hTU hall
end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
