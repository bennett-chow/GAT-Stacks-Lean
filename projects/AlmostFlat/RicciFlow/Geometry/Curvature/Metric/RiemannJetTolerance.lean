/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.SecondJetComposition
import RicciFlow.Geometry.Curvature.Metric.CoordinateRiemannJet
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Uniform Riemann tensor tolerance on a compact reference chart

The norm of the component array is the finite supremum norm in one fixed chart.
It is not a Riemannian tensor norm and does not by itself assert sectional positivity.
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

/-- One positive tolerance, chosen before every candidate smooth metric and every
point of a compact chart set, controls the entire actual covariant Riemann array
from the original coordinate metric derivatives through order two. -/
theorem chartRm04Pi_uniform_tolerance
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, E) M) (α : M)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ (chartAt E α).target)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (y : E), y ∈ K →
      (∀ j ≤ 2, ‖iteratedFDeriv ℝ j (chartGramPi g α) y -
        iteratedFDeriv ℝ j (chartGramPi g₀ α) y‖ < δ) →
      ‖chartRm04Pi g α y - chartRm04Pi g₀ α y‖ < ε := by
  have hU := (chartAt E α).open_target
  have hG := chartGramPi_contDiffOn g₀ α
  have hd := hG.fderiv_of_isOpen hU (m := ∞) (by simp)
  have hdd := hd.fderiv_of_isOpen hU (m := ∞) (by simp)
  have hjet : ContinuousOn (jet2 (chartGramPi g₀ α)) (chartAt E α).target :=
    hG.continuousOn.prodMk (hd.continuousOn.prodMk hdd.continuousOn)
  let C := (jet2 (chartGramPi g₀ α)) '' K
  have hC : IsCompact C := hK.image_of_continuousOn (hjet.mono hKU)
  have hΦ : ∀ a ∈ C, ContinuousAt (jetRm04 (chartModelBasis E)) a := by
    rintro a ⟨y, hy, rfl⟩
    apply (contDiffAt_jetRm04 (chartModelBasis E) ?_).continuousAt
    exact ne_of_gt (chartGramMatrix_det_pos g₀ α ((chartAt E α).map_target (hKU hy)))
  obtain ⟨δ, hδ, ht⟩ := Metric.mem_uniformity_dist.mp
    (hC.uniformContinuousAt_of_continuousAt (jetRm04 (chartModelBasis E)) hΦ
      (Metric.dist_mem_uniformity hε))
  refine ⟨δ, hδ, fun g y hy hclose => ?_⟩
  have hdist : dist (jet2 (chartGramPi g₀ α) y) (jet2 (chartGramPi g α) y) < δ := by
    rw [dist_eq_norm, norm_sub_rev, norm_jet2_sub_eq_max_iterated]
    exact max_lt (hclose 0 (by omega)) (max_lt (hclose 1 (by omega)) (hclose 2 (by omega)))
  have hout := ht hdist (mem_image_of_mem (jet2 (chartGramPi g₀ α)) hy)
  rw [chartRm04Pi_eq_jetRm04 g α (hKU hy), chartRm04Pi_eq_jetRm04 g₀ α (hKU hy)]
  simpa only [Set.mem_ofPred_eq, dist_eq_norm, norm_sub_rev] using hout

end DifferentialGeometry.Geometry.Curvature
