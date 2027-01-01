/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.AtlasVolumeGrowth
import RicciFlow.Geometry.Metric.Family.Extension
import RicciFlow.Topology.FiberBundle.Hausdorff

/-!
# Actual slice-volume bounds from the original local metric hypothesis

The smooth extension supplies actual normal charts while agreeing with the
original metric on the whole closed slab. All bounds transfer to the original
slice volumes and original terminal-metric balls.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry HeatParametrix DifferentialGeometry.Geometry.Riemannian
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Uniform total volume and polynomial growth in the original terminal-metric
balls, over the entire original slab. No kernel or curvature bound is assumed. -/
theorem MetricFamilyLocallySmoothOn.exists_terminal_volume_bounds
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) {T : ℝ} (hT : T ∈ Icc a b) (p : M) :
    ∃ C ≥ 0, ∃ V ≥ 0, ∀ s ∈ Icc a b,
      (sliceVolume g s univ).toReal ≤ V ∧
        ∀ r : ℝ, 0 < r → sliceVolume g s (riemannianBallOf (g T) p r) ≤
          ENNReal.ofReal (C * r ^ Module.finrank ℝ E) := by
  let : T2Space (TangentBundle I M) := FiberBundle.totalSpace_t2Space
  obtain ⟨ε, hε, G, hG, he⟩ :=
    exists_contMDiffOn_metric_family_extension a b (hT.1.trans hT.2) g hg
  have hcollar : Icc (a - ε / 2) (b + ε / 2) ⊆ Ioo (a - ε) (b + ε) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨d⟩ := exists_normalParametrixAtlas (stdOrthonormalBasis ℝ E) G isOpen_Ioo hG
    (fun _ _ => 0) contMDiffOn_const hcollar
  have hGloc : MetricFamilyLocallySmoothOn G a b := by
    intro q hq
    have hq' : q ∈ Ioo (a - ε) (b + ε) ×ˢ univ :=
      ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, mem_univ _⟩
    exact ⟨_, (isOpen_Ioo.prod isOpen_univ).mem_nhds hq',
      fun z => (G z.1).inner z.2, hG, fun _ _ _ => rfl⟩
  obtain ⟨C, hC, V, hV, hv⟩ := d.exists_terminal_volume_bounds hGloc
    (show T ∈ Ioo (a - ε / 2) (b + ε / 2) from
      ⟨by linarith [hT.1], by linarith [hT.2]⟩) p
  refine ⟨C, hC, V, hV, ?_⟩
  intro s hs
  simpa only [sliceVolume, he s hs, he T hT] using hv s hs

end RicciFlow.Analysis.Heat.Evolving
