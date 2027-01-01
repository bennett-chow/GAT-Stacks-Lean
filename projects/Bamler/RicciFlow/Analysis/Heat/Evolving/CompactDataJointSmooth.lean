/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelCompactDataClosedRegularity
import RicciFlow.Geometry.Manifold.LocalClosedHeatCharts

/-! # Intrinsic positive-time smoothness of the actual compact-data evolution -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold Metric DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The compact-data integral of the actual smooth kernel is intrinsically
jointly smooth at every positive time, including the original final face. -/
theorem contMDiffOn_compactDataEvolution_positive
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s : ℝ}
    (hK : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
      (kernelUncurry K) (kernelDomain M a b)) (has : a ≤ s)
    {f : M → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (compactDataEvolution g K s f)) (Ioc s b ×ˢ univ) := by
  apply RicciFlow.Geometry.Manifold.contMDiffOn_of_local_closed_heat_charts
  intro t ht x
  let c := (s + t) / 2
  have hsc : s < c := by dsimp [c]; linarith [ht.1]
  have hct : c < t := by dsimp [c]; linarith [ht.1]
  have hcb : c < b := hct.trans_le ht.2
  let U := (toEuclidean (E := E)).symm ⁻¹' (extChartAt I x).target
  have hU : IsOpen U := (isOpen_extChartAt_target x).preimage
    (toEuclidean (E := E)).symm.continuous
  have hx : toEuclidean (extChartAt I x x) ∈ U := by
    simpa only [U, mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using
      mem_extChartAt_target x
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  refine ⟨c, r, hct, hr, ?_⟩
  exact (contDiffOn_compactDataEvolution_chart (g := g) hK has hsc hcb le_rfl hf hc x).mono
    (Set.prod_mono Subset.rfl hball)

end RicciFlow.Analysis.Heat.Evolving
