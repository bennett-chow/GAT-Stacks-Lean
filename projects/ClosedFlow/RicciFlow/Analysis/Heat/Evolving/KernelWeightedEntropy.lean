/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.AtlasWeightedEntropy
import RicciFlow.Analysis.Heat.Evolving.KernelEntropyControl

/-!
# The original weighted terminal entropy law

The original local metric hypothesis supplies an actual smooth extension and
normal atlas. The original kernel is unchanged on its slab; its weighted
entropy limit therefore transfers back with the original evolving volume.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry HeatParametrix DifferentialGeometry.Geometry.Riemannian
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every full kernel satisfies the exact original weighted terminal entropy
law in the explicit inner-product model, under the original local metric
hypothesis and the original signed measurable moving-weight premises. -/
theorem IsEvolvingHeatKernel.weightedTerminalEntropyLaw
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b) :
    Pseudolocality.WeightedTerminalEntropyLaw g K a b := by
  intro T hT p w w₀ hw hb hl
  refine ⟨hK.eventually_integrable_terminal_entropy_mul hT p w hw hb, ?_⟩
  have hab : a < b := hT.1.trans_le hT.2
  let : T2Space (TangentBundle I M) := FiberBundle.totalSpace_t2Space
  obtain ⟨ε, hε, G, hG, he⟩ := exists_contMDiffOn_metric_family_extension a b hab.le g hg
  have hcollar : Icc (a - ε / 2) (b + ε / 2) ⊆ Ioo (a - ε) (b + ε) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨d⟩ := exists_normalParametrixAtlas (stdOrthonormalBasis ℝ E) G isOpen_Ioo hG
    (fun _ _ => 0) contMDiffOn_const hcollar
  have hKJ : Icc a b ⊆ Ioo (a - ε / 2) (b + ε / 2) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hKJ₀ : Icc a b ⊆ Ioo (a - ε) (b + ε) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hGopen : RicciFlow.Geometry.Metric.Family.LocallySmoothOn G
      (Ioo (a - ε) (b + ε)) := by
    intro q hq
    exact ⟨_, (isOpen_Ioo.prod isOpen_univ).mem_nhds hq,
      fun z => (G z.1).inner z.2, hG, fun _ _ _ => rfl⟩
  have hGloc : MetricFamilyLocallySmoothOn G a b := hGopen.mono hKJ₀
  have hKG : IsEvolvingHeatKernel G a b K :=
    hK.congr_metric (fun t ht => he t ht)
  have h := Pseudolocality.atlasKernel_weightedTerminalEntropyLaw
    (stdOrthonormalBasis ℝ E) G d isOpen_Ioo hGopen hKJ hKJ₀ hKG
    (hKG.closedDensityControl hGloc) (hKG.closedEntropyControl hGloc)
  apply (h T hT p w w₀ hw hb hl).2.congr'
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have htime : T - τ ∈ Icc a b := ⟨by linarith [hτ.2], by linarith [hτ.1, hT.2]⟩
  simp only [sliceVolume, he (T - τ) htime]

end RicciFlow.Analysis.Heat.Evolving
