/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.AtlasKernelUniformDensity
import RicciFlow.Analysis.Heat.Evolving.UniformDensityContract
import RicciFlow.Analysis.Heat.Evolving.KernelMetricCongr
import RicciFlow.Geometry.Metric.Family.Extension
import RicciFlow.Topology.FiberBundle.Hausdorff

/-!
# Uniform terminal-parameter density control from the local metric hypothesis

One actual smooth metric extension supplies a retained atlas. On the original
slab it is the original metric, and the same kernel is a full kernel for that
extension. Both density conclusions therefore concern the original density,
terminal metric and exponential map.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold
open DifferentialGeometry HeatParametrix DifferentialGeometry.Geometry.Riemannian
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

/-- Every full kernel has one exact density envelope and compact-parameter
uniform Gaussian limits under the original local metric hypothesis. -/
theorem IsEvolvingHeatKernel.uniformClosedDensityControl_innerProduct
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b) :
    Pseudolocality.UniformClosedDensityControl g K a b := by
  by_cases hab : a < b
  · let : T2Space (TangentBundle I M) := FiberBundle.totalSpace_t2Space
    obtain ⟨ε, hε, G, hG, he⟩ := exists_contMDiffOn_metric_family_extension a b hab.le g hg
    have hcollar : Icc (a - ε / 2) (b + ε / 2) ⊆ Ioo (a - ε) (b + ε) := by
      intro t ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨d⟩ := exists_normalParametrixAtlas (stdOrthonormalBasis ℝ E) G isOpen_Ioo hG
      (fun _ _ => 0) contMDiffOn_const hcollar
    have hKJ : Icc a b ⊆ Ioo (a - ε / 2) (b + ε / 2) := by
      intro t ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hGloc : MetricFamilyLocallySmoothOn G a b := by
      intro p hp
      have hp' : p ∈ Ioo (a - ε) (b + ε) ×ˢ univ :=
        ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
      exact ⟨_, (isOpen_Ioo.prod isOpen_univ).mem_nhds hp',
        fun q => (G q.1).inner q.2, hG, fun _ _ _ => rfl⟩
    have hKG : IsEvolvingHeatKernel G a b K :=
      hK.congr_metric (fun t ht => he t ht)
    refine ⟨?_, ?_⟩
    · obtain ⟨C, hC, δ, hδ, h⟩ := Pseudolocality.atlasKernel_uniform_normalized_density_envelope
        (stdOrthonormalBasis ℝ E) G d hab hKJ hGloc hKG
      refine ⟨C, hC, δ, hδ, ?_⟩
      intro T hT p τ hτ y
      simpa only [he T ⟨hT.1.le, hT.2⟩] using h T hT p τ hτ y
    · intro S hS hSab R hR η hη
      have h := Pseudolocality.atlasKernel_uniform_normalized_density_limit
        (stdOrthonormalBasis ℝ E) G d isOpen_Ioo hG hab hKJ hGloc hKG hS hSab hR η hη
      filter_upwards [h] with τ hτ T hT p v hv
      have heT := he T ⟨(hSab hT).1.le, (hSab hT).2⟩
      have hvG : (G T).inner p v v ≤ R ^ 2 := by simpa only [heT] using hv
      simpa only [heT] using hτ T hT p v hvG
  · refine ⟨⟨0, le_rfl, 1, zero_lt_one, ?_⟩, ?_⟩
    · intro T hT
      exact (hab (hT.1.trans_le hT.2)).elim
    · intro S _ hSab R _ ε _
      exact Filter.Eventually.of_forall (fun _ T hT =>
        (hab ((hSab hT).1.trans_le (hSab hT).2)).elim)

end RicciFlow.Analysis.Heat.Evolving
