/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.Scalar
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity
import DifferentialGeometry.Geometry.Operator.Gradient.Coordinates

/-! # Actual spatial operators remain jointly smooth at time endpoints -/
set_option autoImplicit false
noncomputable section
open Bundle Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open scoped ContDiff Manifold Topology BigOperators
namespace RicciFlow.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
private theorem chart_partial_smooth {J : Set ℝ} {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (J ×ˢ univ)) (α : M) (i : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => partialDeriv i (scalarOnE (I := I) α (u p.1)) p.2)
      (J ×ˢ interior (extChartAt I α).target) := by
  have hs := (scalarOnE_contDiffOn_prod α hu).mono (Set.prod_mono Subset.rfl interior_subset)
  intro p hp
  exact partialDeriv_joint_contDiffWithinAt
    (fun t y => scalarOnE (I := I) α (u t) y) i isOpen_interior hp.1 hp.2 (hs p hp)

omit [I.Boundaryless] [T2Space M] in
private theorem chart_second_smooth {J : Set ℝ} {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (J ×ˢ univ)) (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => partialDeriv i
      (partialDeriv j (scalarOnE (I := I) α (u p.1))) p.2)
      (J ×ˢ interior (extChartAt I α).target) := by
  intro p hp
  exact partialDeriv_joint_contDiffWithinAt
    (fun t y => partialDeriv j (scalarOnE (I := I) α (u t)) y) i isOpen_interior
    hp.1 hp.2 (chart_partial_smooth hu α j p hp)

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem smooth_of_chart {J : Set ℝ} {u : ℝ → M → ℝ}
    (hu : ∀ α : M, ContDiffOn ℝ ∞
      (fun p : ℝ × E => scalarOnE (I := I) α (u p.1) p.2)
      (J ×ˢ interior (extChartAt I α).target)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (J ×ˢ univ) := by
  apply contMDiffOn_of_locally_contMDiffOn
  intro p hp
  let α := p.2
  let S := J ×ˢ (chartAt H α).source
  refine ⟨univ ×ˢ (chartAt H α).source, isOpen_univ.prod (chartAt H α).open_source,
    ⟨mem_univ _, mem_chart_source H α⟩, ?_⟩
  have hmap : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × E) ∞
      (fun q : ℝ × M => (q.1, extChartAt I α q.2)) S :=
    contMDiffOn_fst.prodMk_space (contMDiffOn_extChartAt.comp contMDiffOn_snd
      (fun q hq => hq.2))
  have hmaps : MapsTo (fun q : ℝ × M => (q.1, extChartAt I α q.2)) S
      (J ×ˢ interior (extChartAt I α).target) := by
    intro q hq
    refine ⟨hq.1, ?_⟩
    rw [(isOpen_extChartAt_target (I := I) α).interior_eq]
    exact (extChartAt I α).map_source (by simpa only [extChartAt_source] using hq.2)
  have hc := (hu α).contMDiffOn.comp hmap hmaps
  refine (hc.congr ?_).mono (fun q hq => ⟨hq.1.1, hq.2.2⟩)
  intro q hq
  simp only [Function.comp_apply, scalarOnE]
  rw [(extChartAt I α).left_inv (by simpa only [extChartAt_source] using hq.2)]
  rfl

variable (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
include hg

omit [I.Boundaryless] [T2Space M] in
private theorem gram_within (α : M) : chartGramFamilySmoothWithinOn g α J :=
  chartGramFamilySmoothWithinOn_of_contMDiffOn g α (chartGramMatrix_joint_contMDiffOn g J hg α)

/-- The actual scalar curvature is jointly smooth on the original time set,
including one-sided endpoints. No extension of a flow equation is required. -/
theorem contMDiffOn_scalar_of_joint_metric :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => metricScalarAt (g p.1) p.2) (J ×ˢ univ) :=
  smooth_of_chart (u := fun t x => metricScalarAt (g t) x) (fun α =>
    scalarOnE_contDiffOn_of_chartGramFamilySmoothWithinOn
    g α (gram_within g hg α))

/-- Actual spatial differentiation preserves joint smoothness on an arbitrary
time set. In particular the Laplacian remains smooth up to the initial endpoint. -/
theorem contMDiffOn_laplacian_of_joint_metric_within {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (J ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => laplacian (LeviCivita (g p.1)) (g p.1) (u p.1) p.2)
      (J ×ˢ univ) := by
  have hus (t : ℝ) (ht : t ∈ J) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨ht, mem_univ x⟩)
  apply smooth_of_chart (u := fun t x => laplacian (LeviCivita (g t)) (g t) (u t) x)
  intro α
  have hc : ContDiffOn ℝ ∞
      (fun p : ℝ × E => ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartInvGramOnE (g p.1) α i j p.2 *
          (partialDeriv i (partialDeriv j (scalarOnE (I := I) α (u p.1))) p.2 -
            ∑ k : Fin (Module.finrank ℝ E), chartChristoffel (g p.1) α i j k p.2 *
              partialDeriv k (scalarOnE (I := I) α (u p.1)) p.2))
      (J ×ˢ interior (extChartAt I α).target) := by
    refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
    refine (chartInvGramOnE_contDiffOn_of_contMDiffOn g hg α i j).mul ?_
    refine (chart_second_smooth hu α i j).sub ?_
    refine ContDiffOn.sum fun k _ => ?_
    exact ContDiffOn.mul (fun p hp =>
      chartChristoffel_contDiffWithinAt g α (gram_within g hg α) i j k hp.1 hp.2)
      (chart_partial_smooth hu α k)
  apply hc.congr
  intro p hp
  have hsrc : (extChartAt I α).symm p.2 ∈ (chartAt H α).source := by
    simpa only [extChartAt_source] using (extChartAt I α).map_target (interior_subset hp.2)
  change laplacian (LeviCivita (g p.1)) (g p.1) (u p.1) ((extChartAt I α).symm p.2) = _
  rw [laplacian_eq_chart_hessian_trace (g p.1) α (hus p.1 hp.1) hsrc]
  simp only [chartHessianTensor_def, chartIteratedPartialDeriv_def, chartInvGramOnE_def,
    (extChartAt I α).right_inv (interior_subset hp.2)]

omit [T2Space M] in
/-- The actual squared gradient norm remains jointly smooth on the original
time set, including its ordinary endpoints. -/
theorem contMDiffOn_gradient_energy_of_joint_metric_within {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (J ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (g p.1).inner p.2 (gradientFun (g p.1) (u p.1) p.2)
        (gradientFun (g p.1) (u p.1) p.2)) (J ×ˢ univ) := by
  apply smooth_of_chart (u := fun t x => (g t).inner x
    (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x))
  intro α
  have hc : ContDiffOn ℝ ∞
      (fun p : ℝ × E => ∑ k : Fin (Module.finrank ℝ E), ∑ i : Fin (Module.finrank ℝ E),
        chartInvGramOnE (g p.1) α k i p.2 *
          partialDeriv i (scalarOnE (I := I) α (u p.1)) p.2 *
          partialDeriv k (scalarOnE (I := I) α (u p.1)) p.2)
      (J ×ˢ interior (extChartAt I α).target) :=
    ContDiffOn.sum fun k _ => ContDiffOn.sum fun i _ =>
      ((chartInvGramOnE_contDiffOn_of_contMDiffOn g hg α k i).mul
        (chart_partial_smooth hu α i)).mul (chart_partial_smooth hu α k)
  apply hc.congr
  intro p hp
  have hbase := extChartAt_symm_mem_trivializationAt_baseSet (I := I) α (interior_subset hp.2)
  have hchart := (extChartAt I α).right_inv (interior_subset hp.2)
  have he := normGradSqFun_eq_chartInvGram_sum (g p.1) α (f := u p.1) hbase
    (by rw [hchart]; exact hp.2)
  simpa only [scalarOnE, normGradSqFun_def, gradient_eq_gradFun, hchart,
    chartInvGramOnE_def] using he

end RicciFlow.Geometry.Operator
