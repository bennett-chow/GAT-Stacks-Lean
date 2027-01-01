/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelRestriction
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCoreSmoothSolutions
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelEvolution

/-!
# Actual collar kernels and fixed-pole local smooth extensions

A larger-slab kernel is constructed from the original local metric hypothesis.
Restriction and genuine solution uniqueness identify it with every original
classical core on the entire original positive-gap domain. This provides local
smooth extensions in the later spacetime variables, including the terminal time.
It does not yet assert joint smoothness in both spacetime pairs.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
namespace RicciFlow.Analysis.Heat.Evolving
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle I M)]

/-- One actual larger-slab classical kernel agrees with the original kernel
at every original positive gap. Both the coefficient extension and the larger
kernel are constructed outputs, not additional assumptions. -/
theorem IsClassicalHeatKernelCore.exists_collar
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsClassicalHeatKernelCore g a b K) (hab : a ≤ b)
    (hg : MetricFamilyLocallySmoothOn g a b) :
    ∃ ε > 0, ∃ G : ℝ → SmoothRiemannianMetric I M, ∃ L : KernelFunction M,
      EqOn G g (Icc a b) ∧ MetricFamilyLocallySmoothOn G (a - ε) (b + ε) ∧
      IsClassicalHeatKernelCore G (a - ε) (b + ε) L ∧
      EqOn (kernelUncurry L) (kernelUncurry K) (kernelDomain M a b) := by
  obtain ⟨δ, hδ, G, hG, he⟩ := exists_contMDiffOn_metric_family_extension a b hab g hg
  let ε := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hsub : Icc (a - ε) (b + ε) ⊆ Ioo (a - δ) (b + δ) := by
    intro t ht
    dsimp only [ε] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hlocal : MetricFamilyLocallySmoothOn G (a - ε) (b + ε) := by
    intro p hp
    exact ⟨Ioo (a - δ) (b + δ) ×ˢ univ,
      (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hsub hp.1, hp.2⟩,
      fun q => (G q.1).inner q.2, hG, fun _ _ _ => rfl⟩
  obtain ⟨L, hL, _⟩ := exists_classicalHeatKernelCore G (by linarith) hlocal
  have hLa : IsClassicalHeatKernelCore g a b L :=
    (hL.restrict (by linarith) (by linarith)).congr_metric (fun t ht => (he t ht).symm)
  exact ⟨ε, hε, G, L, he, hlocal, hL, hK.unique hLa⟩

/-- Every actual original fixed-pole core is jointly smooth in later time and
space at positive gaps, retaining the original terminal endpoint. -/
theorem IsClassicalHeatKernelCore.contMDiffOn_fixed_pole
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsClassicalHeatKernelCore g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    {s : ℝ} (has : a ≤ s) (y : M) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => K p.2 p.1 y s) (Ioc s b ×ˢ univ) := by
  intro p hp
  let r := (s + p.1) / 2
  have hsr : s < r := by dsimp only [r]; linarith [hp.1.1]
  have hrp : r < p.1 := by dsimp only [r]; linarith [hp.1.1]
  have hrb : r < b := hrp.trans_le hp.1.2
  have hφ := hK.spatialSmooth s r has hsr hrb.le y
  have hh := hK.smoothInitial hg r ⟨has.trans hsr.le, hrb⟩ _ hφ
  have he : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => K q.2 q.1 y s) (Icc r b ×ˢ univ) := by
    apply hh.congr
    intro q hq
    exact (hK.evolution_fixed_pole has hsr hq.1.1 hq.1.2 y q.2).symm
  apply (he p ⟨⟨hrp.le, hp.1.2⟩, hp.2⟩).mono_of_mem_nhdsWithin
  have hn : {q : ℝ × M | r < q.1} ∈ 𝓝 p :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds hrp
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with q hq hrq
  exact ⟨⟨hrq.le, hq.1.2⟩, hq.2⟩

/-- Local smooth extensions of the actual fixed-pole kernel exist at every
positive-gap later spacetime point, including the original terminal endpoint.
The extension is an actual larger-slab kernel with the same original values. -/
theorem IsClassicalHeatKernelCore.fixed_pole_local_extension
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsClassicalHeatKernelCore g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    {s t : ℝ} (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (y x : M) :
    ∃ U ∈ 𝓝 (t, x), ∃ F : ℝ × M → ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ F U ∧
      EqOn F (fun p : ℝ × M => K p.2 p.1 y s) (U ∩ (Ioc s b ×ˢ univ)) := by
  obtain ⟨ε, hε, G, L, _, hG, hL, he⟩ := hK.exists_collar (has.trans (hst.le.trans htb)) hg
  let U : Set (ℝ × M) := Ioo s (b + ε) ×ˢ univ
  have hs : a - ε ≤ s := by linarith
  refine ⟨U, (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hst, by linarith⟩, mem_univ _⟩,
    fun p => L p.2 p.1 y s, (hL.contMDiffOn_fixed_pole hG hs y).mono
      (Set.prod_mono Ioo_subset_Ioc_self Subset.rfl), ?_⟩
  intro p hp
  exact he (x := (p, (s, y))) ⟨has, hp.2.1.1, hp.2.1.2⟩

end RicciFlow.Analysis.Heat.Evolving
