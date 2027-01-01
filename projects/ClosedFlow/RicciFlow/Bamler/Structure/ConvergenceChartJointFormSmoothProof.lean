/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueLocalJointMetricProof
import RicciFlow.Analysis.Heat.Evolving.KernelMetricRegularity
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness

/-! # Joint smoothness of the coordinate forms of an atlas member

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31, journal
9.21(a)). This file proves `ConvergenceChartJointFormSmoothStatement`.

* `isRicciFlowOn_contMDiffOn_interior`: a smooth Ricci flow on `J` is jointly smooth, as a
  section of the bundle of bilinear forms, on `interior J × M`
  (`MetricFamilyLocallySmoothOn.contMDiffOn_interior` on a slab around each interior time).
* `contMDiffOn_localPullMetric_family`: pulling a jointly smooth family back by one fixed local
  diffeomorphism keeps it jointly smooth (`chartGramMatrix_joint_contMDiffOn_of_pullback`).
* `lrsmForm_joint_contDiffOn`: joint smoothness of the coordinate forms from that of the Gram
  entries.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.Coordinates
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u v
namespace RicciFlow.Bamler.Structure

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **A smooth Ricci flow is jointly smooth at interior times**: on `interior J × M` the metric
tensor `(t, x) ↦ g_t(x)` is a smooth section of the bundle of bilinear forms. -/
theorem isRicciFlowOn_contMDiffOn_interior {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hg : RicciFlow.Geometry.IsRicciFlowOn g J) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (interior J ×ˢ univ) := by
  intro p hp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p.1 hp.1
  have hmem : ∀ s, |s - p.1| < ε → s ∈ J := fun s hs =>
    interior_subset (hball (by rwa [Metric.mem_ball, Real.dist_eq]))
  have hc : p.1 - ε / 2 ∈ J := hmem _ (by rw [abs_lt]; constructor <;> linarith)
  have hd : p.1 + ε / 2 ∈ J := hmem _ (by rw [abs_lt]; constructor <;> linarith)
  have h := (hg.locallySmooth _ hc _ hd (by linarith)).contMDiffOn_interior
  exact (h.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
    ⟨⟨by linarith, by linarith⟩, mem_univ _⟩)).contMDiffWithinAt

omit [I.Boundaryless] [T2Space M] in
/-- Joint smoothness of the chart Gram entries from that of the chart Gram matrix (the private
`chartGramOnE_contDiffOn_of_chartGram` of DifferentialGeometry). -/
theorem chartGramOnE_joint_contDiffOn_of_chartGramMatrix
    (g : ℝ → SmoothRiemannianMetric I M) (A : Set ℝ) (x : M)
    (i j : Fin (Module.finrank ℝ E))
    (hgram : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => chartGramMatrix (g p.1) x p.2 i j)
      (A ×ˢ (trivializationAt E (TangentSpace I) x).baseSet)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => chartGramOnE (g p.1) x i j p.2)
      (A ×ˢ (extChartAt I x).target) := by
  have harg : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × E => (p.1, (extChartAt I x).symm p.2))
      (A ×ˢ (extChartAt I x).target) :=
    contMDiffOn_fst.prodMk ((contMDiffOn_extChartAt_symm x).comp contMDiffOn_snd
      (fun p hp => hp.2))
  have hh := hgram.comp harg (fun p hp =>
    ⟨hp.1, extChartAt_symm_mem_trivializationAt_baseSet x hp.2⟩)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hh
  exact hh.contDiffOn

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- **Pull-back of a jointly smooth family by one local diffeomorphism**: the chart Gram entries
of `t ↦ f^* g_t` are jointly smooth on `A × e.target`. -/
theorem chartGramOnE_localPullMetric_joint_contDiffOn (g : ℝ → SmoothRiemannianMetric I M)
    (A : Set ℝ)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (A ×ˢ (univ : Set M)))
    (f : N → M) (hf : IsLocalDiffeomorph J I ∞ f) (x₀ : N) (i j : Fin (Module.finrank ℝ F)) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × F => chartGramOnE (localPullMetric (g p.1) f hf) x₀ i j p.2)
      (A ×ˢ (extChartAt J x₀).target) :=
  chartGramOnE_joint_contDiffOn_of_chartGramMatrix (fun t => localPullMetric (g t) f hf) A x₀
    i j (chartGramMatrix_joint_contMDiffOn_of_pullback g A hg
      (fun t => localPullMetric (g t) f hf) f hf.contMDiff
      (fun t _ x u w => localPullMetric_inner (g t) f hf x u w) x₀ i j)

end Generic

section Form

variable {d : ℕ} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) M'] [IsManifold (𝓡 d) ∞ M']

/-- **Joint smoothness of coordinate forms from that of the Gram entries.** -/
theorem lrsmForm_joint_contDiffOn (g : ℝ → SmoothRiemannianMetric (𝓡 d) M') (α : M')
    {S : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    (h : ∀ i j, ContDiffOn ℝ ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) => chartGramOnE (g q.1) α i j q.2) S) :
    ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin d) => lrsmForm (g q.1) α q.2) S := by
  unfold lrsmForm
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (h i j).smul contDiffOn_const

end Form

/-- **`ConvergenceChartJointFormSmoothStatement`**: the coordinate forms of the limit chart
metrics, and of the pulled-back stage metrics for all large `k`, are jointly smooth on
`interior K.lim.times × (extChartAt p₀).target`. -/
theorem convergenceChartJointFormSmooth : ConvergenceChartJointFormSmoothStatement.{u, v} := by
  intro I P A C J K p₀
  refine ⟨lrsmForm_joint_contDiffOn _ p₀ fun i j => chartGramOnE_joint_contDiffOn
    K.lim.metric (interior K.lim.times)
    (isRicciFlowOn_contMDiffOn_interior K.lim.isRicciFlowOn) p₀ i j, ?_⟩
  filter_upwards [K.eventually_embedding] with k hk
  have hpull : ∀ σ, ccjmPull K k σ =
      localPullMetric ((K.chart k).metric σ) (K.toCarrier k) hk.2.2 := fun σ =>
    dite_eq_left hk.2.2
  simp only [hpull]
  have hsm := (isRicciFlowOn_contMDiffOn_interior (K.chart k).isRicciFlowOn).mono
    (prod_mono (interior_mono hk.1) subset_rfl)
  exact lrsmForm_joint_contDiffOn (fun σ => localPullMetric ((K.chart k).metric σ)
    (K.toCarrier k) hk.2.2) p₀ fun i j =>
    chartGramOnE_localPullMetric_joint_contDiffOn (K.chart k).metric _ hsm (K.toCarrier k)
      hk.2.2 p₀ i j

end RicciFlow.Bamler.Structure
