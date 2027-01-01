/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.SecondJetComposition
import RicciFlow.Geometry.Curvature.Metric.RiemannNormJet
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Uniform Riemannian curvature norm tolerance on a compact reference chart

The conclusion compares the actual curvature norms measured in their respective
metrics. Flat reference points are allowed; no derivative of the norm is asserted.
-/

noncomputable section
open Set Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Analysis
open DifferentialGeometry.Tensor.Coordinates ChartedSpace IsManifold

namespace DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- Original metric coordinate derivatives through order two control the actual
curvature norm in the candidate metric, uniformly near a compact reference chart.
The same delta works for all candidate metrics and points; no inverse-metric bound
is supplied by the caller. -/
theorem curvDerivNorm_zero_chart_uniform_tolerance
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, E) M) (α : M)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ (chartAt E α).target)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (y : E), y ∈ K →
      (∀ j ≤ 2, ‖iteratedFDeriv ℝ j (chartGramPi g α) y -
        iteratedFDeriv ℝ j (chartGramPi g₀ α) y‖ < δ) →
      |CheegerGromovCompactness.curvDerivNorm 0 g ((extChartAt 𝓘(ℝ, E) α).symm y) -
        CheegerGromovCompactness.curvDerivNorm 0 g₀ ((extChartAt 𝓘(ℝ, E) α).symm y)| < ε := by
  have hU := (chartAt E α).open_target
  have hG := chartGramPi_contDiffOn g₀ α
  have hd := hG.fderiv_of_isOpen hU (m := ∞) (by simp)
  have hdd := hd.fderiv_of_isOpen hU (m := ∞) (by simp)
  have hjet : ContinuousOn (jet2 (chartGramPi g₀ α)) (chartAt E α).target :=
    hG.continuousOn.prodMk (hd.continuousOn.prodMk hdd.continuousOn)
  let C := (jet2 (chartGramPi g₀ α)) '' K
  have hC : IsCompact C := hK.image_of_continuousOn (hjet.mono hKU)
  have hΦ : ∀ a ∈ C, ContinuousAt (fun p => Real.sqrt (jetRmNormSq (chartModelBasis E) p)) a := by
    rintro a ⟨y, hy, rfl⟩
    apply continuousAt_sqrt_jetRmNormSq (chartModelBasis E) ?_
    exact ne_of_gt (chartGramMatrix_det_pos g₀ α ((chartAt E α).map_target (hKU hy)))
  obtain ⟨δ, hδ, ht⟩ := Metric.mem_uniformity_dist.mp
    (hC.uniformContinuousAt_of_continuousAt
      (fun p => Real.sqrt (jetRmNormSq (chartModelBasis E) p)) hΦ
      (Metric.dist_mem_uniformity hε))
  refine ⟨δ, hδ, fun g y hy hclose => ?_⟩
  have hdist : dist (jet2 (chartGramPi g₀ α) y) (jet2 (chartGramPi g α) y) < δ := by
    rw [dist_eq_norm, norm_sub_rev, norm_jet2_sub_eq_max_iterated]
    exact max_lt (hclose 0 (by omega)) (max_lt (hclose 1 (by omega)) (hclose 2 (by omega)))
  have hout := ht hdist (mem_image_of_mem (jet2 (chartGramPi g₀ α)) hy)
  rw [curvDerivNorm_zero_chart_eq_sqrt_jetRmNormSq g α (hKU hy),
    curvDerivNorm_zero_chart_eq_sqrt_jetRmNormSq g₀ α (hKU hy)]
  simpa only [Set.mem_ofPred_eq, Real.dist_eq, abs_sub_comm] using hout

end DifferentialGeometry.Geometry.Curvature
