/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.SecondJetComposition
import RicciFlow.Geometry.Curvature.Metric.CoordinateScalarJet
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Uniform scalar curvature tolerance on a compact reference chart

One tolerance, chosen before every candidate smooth metric, controls literal scalar
jets through order two from the original coordinate Gram jets through order four.
All norms are the standard multilinear operator norms in the fixed chart. This
statement does not claim comparison with covariant norms or a curvature-tensor bound.
-/

noncomputable section
open Set Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates
open ChartedSpace IsManifold

namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

omit [T2Space M] in
private theorem gramJet_contDiffOn (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (α : M) :
    ContDiffOn ℝ ∞ (jet2 (chartGramPi g α)) (chartAt E α).target := by
  have hU := (chartAt E α).open_target
  have hG := chartGramPi_contDiffOn g α
  have hd := hG.fderiv_of_isOpen hU (m := ∞) (by simp)
  have hdd := hd.fderiv_of_isOpen hU (m := ∞) (by simp)
  exact hG.prodMk (hd.prodMk hdd)

/-- The second jet of literal scalar curvature equals the shared formal chain-rule
map, because the scalar formula holds throughout the open chart target. -/
theorem metricScalarAt_chart_jet2_eq (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (α : M) {y : E} (hy : y ∈ (chartAt E α).target) :
    jet2 (fun z => metricScalarAt g ((extChartAt 𝓘(ℝ, E) α).symm z)) y =
      secondJetComp (jetScalar (chartModelBasis E)) (jet2 (jet2 (chartGramPi g α)) y) := by
  have hU := (chartAt E α).open_target
  have he : (fun z => metricScalarAt g ((extChartAt 𝓘(ℝ, E) α).symm z))
      =ᶠ[𝓝 y] jetScalar (chartModelBasis E) ∘ jet2 (chartGramPi g α) := by
    filter_upwards [hU.mem_nhds hy] with z hz
    exact metricScalarAt_chart_eq_jetScalar g α (by simpa using hz)
  have hj : jet2 (fun z => metricScalarAt g ((extChartAt 𝓘(ℝ, E) α).symm z)) y =
      jet2 (jetScalar (chartModelBasis E) ∘ jet2 (chartGramPi g α)) y :=
    Prod.ext he.eq_of_nhds (Prod.ext he.fderiv_eq (he.fderiv.fderiv_eq))
  rw [hj]
  apply jet2_comp
  · apply (contDiffAt_jetScalar (chartModelBasis E) ?_).of_le (by simp)
    exact ne_of_gt (chartGramMatrix_det_pos g α ((chartAt E α).map_target hy))
  · exact ((gramJet_contDiffOn g α).contDiffAt (hU.mem_nhds hy)).of_le (by simp)

/-- On a fixed compact reference chart set, one metric-two-jet tolerance controls
the literal scalar difference for EVERY actual smooth perturbing metric.
The compact set may be empty or have empty interior, and dimension zero is allowed. -/
theorem metricScalarAt_chart_uniform_value_tolerance
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, E) M) (α : M)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ (chartAt E α).target)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (y : E), y ∈ K →
      ‖jet2 (chartGramPi g α) y - jet2 (chartGramPi g₀ α) y‖ < δ →
      |metricScalarAt g ((extChartAt 𝓘(ℝ, E) α).symm y) -
        metricScalarAt g₀ ((extChartAt 𝓘(ℝ, E) α).symm y)| < ε := by
  have hU : IsOpen (chartAt E α).target := (chartAt E α).open_target
  have hG := chartGramPi_contDiffOn g₀ α
  have hd := hG.fderiv_of_isOpen hU (m := ∞) (by simp)
  have hdd := hd.fderiv_of_isOpen hU (m := ∞) (by simp)
  have hjet : ContinuousOn (jet2 (chartGramPi g₀ α)) (chartAt E α).target :=
    hG.continuousOn.prodMk (hd.continuousOn.prodMk hdd.continuousOn)
  let C := (jet2 (chartGramPi g₀ α)) '' K
  have hC : IsCompact C := hK.image_of_continuousOn (hjet.mono hKU)
  have hΦ : ∀ a ∈ C, ContinuousAt (jetScalar (chartModelBasis E)) a := by
    rintro a ⟨y, hy, rfl⟩
    apply (contDiffAt_jetScalar (chartModelBasis E) ?_).continuousAt
    change (Matrix.of (chartGramPi g₀ α y)).det ≠ 0
    exact ne_of_gt (chartGramMatrix_det_pos g₀ α ((chartAt E α).map_target (hKU hy)))
  obtain ⟨δ, hδ, ht⟩ := (Metric.mem_uniformity_dist
    (α := MatJet E (Module.finrank ℝ E))).mp
    (hC.uniformContinuousAt_of_continuousAt (jetScalar (chartModelBasis E)) hΦ
      (Metric.dist_mem_uniformity hε))
  refine ⟨δ, hδ, fun g y hy hclose => ?_⟩
  have hdist : dist (jet2 (chartGramPi g₀ α) y) (jet2 (chartGramPi g α) y) < δ := by
    rw [@dist_eq_norm (MatJet E (Module.finrank ℝ E)) _
      (jet2 (chartGramPi g₀ α) y) (jet2 (chartGramPi g α) y), norm_sub_rev]
    exact hclose
  have hout := ht hdist (mem_image_of_mem (jet2 (chartGramPi g₀ α)) hy)
  have hy' : y ∈ (extChartAt 𝓘(ℝ, E) α).target := by simpa using hKU hy
  rw [metricScalarAt_chart_eq_jetScalar g α hy', metricScalarAt_chart_eq_jetScalar g₀ α hy']
  simpa only [Set.mem_ofPred_eq, Real.dist_eq, abs_sub_comm] using hout


/-- On a compact reference chart set, original metric jets through order four
uniformly control all literal scalar jets through order two. The same positive
δ works for every candidate smooth metric and every point of the compact set. -/
theorem metricScalarAt_chart_uniform_tolerance
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, E) M) (α : M)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ (chartAt E α).target)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (y : E), y ∈ K →
      (∀ j ≤ 4, ‖iteratedFDeriv ℝ j (chartGramPi g α) y -
        iteratedFDeriv ℝ j (chartGramPi g₀ α) y‖ < δ) →
      ∀ j ≤ 2, ‖iteratedFDeriv ℝ j
        (fun z => metricScalarAt g ((extChartAt 𝓘(ℝ, E) α).symm z)) y -
        iteratedFDeriv ℝ j
        (fun z => metricScalarAt g₀ ((extChartAt 𝓘(ℝ, E) α).symm z)) y‖ < ε := by
  have hU := (chartAt E α).open_target
  have hA := gramJet_contDiffOn g₀ α
  have hdA := hA.fderiv_of_isOpen hU (m := ∞) (by simp)
  have hddA := hdA.fderiv_of_isOpen hU (m := ∞) (by simp)
  have hJ : ContinuousOn (jet2 (jet2 (chartGramPi g₀ α))) (chartAt E α).target :=
    hA.continuousOn.prodMk (hdA.continuousOn.prodMk hddA.continuousOn)
  let C := (jet2 (jet2 (chartGramPi g₀ α))) '' K
  have hC : IsCompact C := hK.image_of_continuousOn (hJ.mono hKU)
  let Φ := secondJetComp (E := E) (jetScalar (chartModelBasis E))
  have hΦ : ∀ a ∈ C, ContinuousAt Φ a := by
    rintro a ⟨y, hy, rfl⟩
    apply continuousAt_secondJetComp
    apply (contDiffAt_jetScalar (chartModelBasis E) ?_).of_le (by simp)
    exact ne_of_gt (chartGramMatrix_det_pos g₀ α ((chartAt E α).map_target (hKU hy)))
  obtain ⟨δ, hδ, ht⟩ := Metric.mem_uniformity_dist.mp
    (hC.uniformContinuousAt_of_continuousAt Φ hΦ (Metric.dist_mem_uniformity hε))
  refine ⟨δ, hδ, fun g y hy hclose => ?_⟩
  have hGy := ((chartGramPi_contDiffOn g α).contDiffAt (hU.mem_nhds (hKU hy))).of_le
    (by simp : (4 : WithTop ℕ∞) ≤ ∞)
  have hG₀y := ((chartGramPi_contDiffOn g₀ α).contDiffAt (hU.mem_nhds (hKU hy))).of_le
    (by simp : (4 : WithTop ℕ∞) ≤ ∞)
  have hdist : dist (jet2 (jet2 (chartGramPi g₀ α)) y)
      (jet2 (jet2 (chartGramPi g α)) y) < δ := by
    rw [dist_eq_norm, norm_sub_rev, norm_jet2_jet2_sub_eq_max_iterated hGy hG₀y]
    exact max_lt (hclose 0 (by omega)) (max_lt (hclose 1 (by omega))
      (max_lt (hclose 2 (by omega)) (max_lt (hclose 3 (by omega)) (hclose 4 (by omega)))))
  have hout := ht hdist (mem_image_of_mem (jet2 (jet2 (chartGramPi g₀ α))) hy)
  have hnorm : ‖jet2 (fun z => metricScalarAt g ((extChartAt 𝓘(ℝ, E) α).symm z)) y -
      jet2 (fun z => metricScalarAt g₀ ((extChartAt 𝓘(ℝ, E) α).symm z)) y‖ < ε := by
    rw [metricScalarAt_chart_jet2_eq g α (hKU hy),
      metricScalarAt_chart_jet2_eq g₀ α (hKU hy)]
    simpa only [Set.mem_ofPred_eq, dist_eq_norm, norm_sub_rev] using hout
  rw [norm_jet2_sub_eq_max_iterated, max_lt_iff, max_lt_iff] at hnorm
  intro j hj
  interval_cases j
  · exact hnorm.1
  · exact hnorm.2.1
  · exact hnorm.2.2

end DifferentialGeometry.Geometry.Curvature
