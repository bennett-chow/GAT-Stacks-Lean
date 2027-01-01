/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.TensorNorm
import DifferentialGeometry.Geometry.Metric.Family.Regularity.JointDifferentialOperator

/-!
# Actual Hessian norm regularity through time endpoints

Spatial derivatives are taken in open charts; time derivatives stay within J.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter Manifold
open scoped ContDiff Topology Manifold BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle
namespace RicciFlow.Geometry.Metric.Family
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Spatial chart partial derivatives retain joint smoothness on a time set. -/
theorem scalarPartial_joint_within {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (J ×ˢ univ))
    (α : M) (i : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => partialDeriv i (scalarOnE (I := I) α (u p.1)) p.2)
      (J ×ˢ interior (extChartAt I α).target) := by
  have hscalar := (scalarOnE_contDiffOn_prod α hu).mono
    (Set.prod_mono Subset.rfl interior_subset)
  exact ((DifferentialGeometry.Analysis.spatialFDeriv_contDiffOn
    (G := fun t y => scalarOnE (I := I) α (u t) y) hJ isOpen_interior hscalar).clm_apply
    (contDiffOn_const (c := chartModelBasis E i))).congr (fun _ _ => rfl)

private theorem scalarSecondPartial_joint_within {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (J ×ˢ univ))
    (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × E => partialDeriv i (partialDeriv j (scalarOnE (I := I) α (u p.1))) p.2)
      (J ×ˢ interior (extChartAt I α).target) := by
  exact ((DifferentialGeometry.Analysis.spatialFDeriv_contDiffOn
    (G := fun t y => partialDeriv j (scalarOnE (I := I) α (u t)) y)
    hJ isOpen_interior (scalarPartial_joint_within hJ hu α j)).clm_apply
    (contDiffOn_const (c := chartModelBasis E i))).congr (fun _ _ => rfl)

/-- The actual squared Hessian norm is jointly smooth up to any time boundary
with unique within derivatives. No open time extension is assumed. -/
theorem contMDiffOn_hessian_norm_sq [I.Boundaryless] [T2Space M]
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (J ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => normSq0S (g p.1) p.2 2 (hessTensorAt (g p.1) (u p.1) p.2))
      (J ×ˢ univ) := by
  classical
  apply normSq0S_jointContMDiffOn g (fun r y => hessTensorAt (g r) (u r) y)
    (chartGramMatrix_joint_contMDiffOn g J hg)
  intro α N r hr
  have hus (z : ℝ) (hz : z ∈ J) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u z) := by
    apply contMDiffOn_univ.mp
    exact hu.curry_right.mono (fun y _ => ⟨hz, mem_univ y⟩)
  let S := J ×ˢ (chartAt H α).source
  have hmap : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × E) ∞
      (fun q : ℝ × M => (q.1, extChartAt I α q.2)) S :=
    contMDiffOn_fst.prodMk_space (contMDiffOn_extChartAt.comp contMDiffOn_snd
      (fun q hq => hq.2))
  have hmaps : MapsTo (fun q : ℝ × M => (q.1, extChartAt I α q.2)) S
      (J ×ˢ interior (extChartAt I α).target) := by
    intro q hq
    refine ⟨hq.1, ?_⟩
    rw [(isOpen_extChartAt_target (I := I) α).interior_eq]
    apply (extChartAt I α).map_source
    simpa only [extChartAt_source] using hq.2
  have hc : ContDiffOn ℝ ∞
      (fun p : ℝ × E => partialDeriv (N 0)
        (partialDeriv (N 1) (scalarOnE (I := I) α (u p.1))) p.2 -
          ∑ k, chartChristoffel (g p.1) α (N 0) (N 1) k p.2 *
            partialDeriv k (scalarOnE (I := I) α (u p.1)) p.2)
      (J ×ˢ interior (extChartAt I α).target) :=
    (scalarSecondPartial_joint_within hJ hu α (N 0) (N 1)).sub
      (ContDiffOn.sum fun k _ =>
        (chartChristoffelOnE_contDiffOn_of_contMDiffOn g hg hJ α (N 0) (N 1) k).mul
          (scalarPartial_joint_within hJ hu α k))
  have hresult := hc.contMDiffOn.comp hmap hmaps
  have heq : ∀ q ∈ S,
      hessTensorAt (g q.1) (u q.1) q.2 (fun a => chartBasisVecFiber α (N a) q.2) =
        (fun p : ℝ × E => partialDeriv (N 0)
          (partialDeriv (N 1) (scalarOnE (I := I) α (u p.1))) p.2 -
            ∑ k, chartChristoffel (g p.1) α (N 0) (N 1) k p.2 *
              partialDeriv k (scalarOnE (I := I) α (u p.1)) p.2)
          (q.1, extChartAt I α q.2) := by
    intro q hq
    have hslots : (fun a => chartBasisVecFiber (I := I) α (N a) q.2) =
        vec2 (chartBasisVecFiber α (N 0) q.2) (chartBasisVecFiber α (N 1) q.2) := by
      funext a
      fin_cases a <;> rfl
    rw [hslots, hessTensorAt_apply, hessFun_eq_abstract _ (hus q.1 hq.1),
      chartAlphaMatrixIdentity_holds _ α (hus q.1 hq.1) hq.2]
    rfl
  have hh := hresult.congr heq
  exact (hh (r, α) ⟨hr, mem_chart_source H α⟩).mono_of_mem_nhdsWithin
    (prodOpen_nhdsWithin (chartAt H α).open_source (mem_chart_source H α) J r)
end RicciFlow.Geometry.Metric.Family
