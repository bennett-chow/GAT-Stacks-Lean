/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothMapTopology
import DifferentialGeometry.Geometry.Operator.Gradient.Coordinates
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.ChartGramRegularity

/-! # Joint continuity of the actual metric gradient norm

A continuous family in the genuine smooth-function topology supplies the actual
first chart jets. The inverse-Gram formula identifies their quadratic contraction
with the squared norm of the intrinsic gradient for a fixed metric.
-/
noncomputable section
open Set Manifold IsManifold Filter Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Tensor.Coordinates

namespace DifferentialGeometry.Geometry.Operator
variable {E M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [TopologicalSpace P]

/-- The literal squared metric-gradient norm is jointly continuous in an
arbitrary topological parameter and the manifold point. Only original smooth-
function-family continuity is assumed; no parameter derivative or compactness
of the manifold is needed. The model may have dimension zero. -/
theorem continuous_normGradSqFun_of_continuous (q : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {f : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯} (hf : Continuous f) :
    Continuous (fun z : P × M => normGradSqFun q (f z.1) z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z₀
  let e : SmoothMapTopology.Chart E M :=
    ⟨chartAt E z₀.2, chart_mem_maximalAtlas z₀.2⟩
  let D (i : Fin (Module.finrank ℝ E)) (z : P × e.val.target) :=
    fderiv ℝ (f z.1 ∘ e.val.symm) z.2 (chartModelBasis E i)
  have hD (i : Fin (Module.finrank ℝ E)) : Continuous (D i) := by
    have h := (continuous_eval_const (fun _ : Fin 1 => chartModelBasis E i)).comp
      ((SmoothMapTopology.continuous_iff_joint_chartJet f).mp hf e 1)
    apply h.congr
    intro z
    dsimp only [Function.comp_apply]
    rw [SmoothMapTopology.chartJet_apply,
      iteratedFDerivWithin_one_apply (e.val.open_target.uniqueDiffOn z.2 z.2.property),
      fderivWithin_of_isOpen e.val.open_target z.2.property]
  let S (z : P × e.val.target) :=
    ∑ k : Fin (Module.finrank ℝ E), ∑ i : Fin (Module.finrank ℝ E),
      chartInvGramOnE q z₀.2 k i z.2 * D i z * D k z
  have hS : Continuous S := by
    apply continuous_finsetSum _
    intro k _
    apply continuous_finsetSum _
    intro i _
    have hG : Continuous (fun z : P × e.val.target => chartInvGramOnE q z₀.2 k i z.2) := by
      have h := (chartInvGramOnE_contDiffOn q z₀.2 k i).continuousOn
      apply h.comp_continuous (continuous_subtype_val.comp continuous_snd)
      intro z
      simp [e]
    exact (hG.mul (hD i)).mul (hD k)
  have hc : ContinuousOn (fun z : P × M => normGradSqFun q (f z.1) z.2)
      (univ ×ˢ e.val.source) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let φ : (univ ×ˢ e.val.source : Set (P × M)) → P × e.val.target :=
      fun z => (z.val.1, ⟨e.val z.val.2, e.val.map_source z.property.2⟩)
    have hφ : Continuous φ := continuous_subtype_val.fst.prodMk
      ((e.val.continuousOn.comp_continuous continuous_subtype_val.snd
        (fun z => z.property.2)).subtype_mk _)
    apply (hS.comp hφ).congr
    intro z
    have hx : z.val.2 ∈ (chartAt E z₀.2).source := z.property.2
    have hb : z.val.2 ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) z₀.2).baseSet := by
      rwa [trivializationAt_baseSet_eq_chartAt_source]
    have hi : extChartAt 𝓘(ℝ, E) z₀.2 z.val.2 ∈
        interior (extChartAt 𝓘(ℝ, E) z₀.2).target := by
      rw [(isOpen_extChartAt_target (I := 𝓘(ℝ, E)) z₀.2).interior_eq]
      simpa [e] using e.val.map_source z.property.2
    change S (φ z) = normGradSqFun q (f z.val.1) z.val.2
    rw [normGradSqFun_eq_chartInvGram_sum q z₀.2 hb hi]
    have hscalar : scalarOnE (I := 𝓘(ℝ, E)) z₀.2 (f z.val.1) = f z.val.1 ∘ e.val.symm := by
      funext y
      simp [scalarOnE, e]
    rw [hscalar]
    have hcoord : extChartAt 𝓘(ℝ, E) z₀.2 z.val.2 = e.val z.val.2 := by simp [e]
    have hinv : (extChartAt 𝓘(ℝ, E) z₀.2).symm (e.val z.val.2) = z.val.2 := by
      simpa [e] using e.val.left_inv z.property.2
    change (∑ k : Fin (Module.finrank ℝ E), ∑ i : Fin (Module.finrank ℝ E),
        chartInvGramOnE q z₀.2 k i (e.val z.val.2) * D i (φ z) * D k (φ z)) = _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro i _
    rw [chartInvGramOnE_def, hinv]
    change chartInvGramMatrix q z₀.2 z.val.2 k i *
      fderiv ℝ (f z.val.1 ∘ e.val.symm) (e.val z.val.2) (chartModelBasis E i) *
      fderiv ℝ (f z.val.1 ∘ e.val.symm) (e.val z.val.2) (chartModelBasis E k) = _
    simp only [partialDeriv, hcoord]
  exact hc.continuousAt ((isOpen_univ.prod e.val.open_source).mem_nhds
    ⟨mem_univ _, mem_chart_source E z₀.2⟩)
end DifferentialGeometry.Geometry.Operator
