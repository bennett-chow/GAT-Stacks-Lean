/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalClassicalKernelCore
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCoreCongr
import RicciFlow.Geometry.Metric.Family.Extension
import RicciFlow.Analysis.Heat.Evolving.NormalKernelCompactFamily

/-!
# Original kernel smoothness in the compact pole space

The actual corrected kernel represents the constructed continuous-data
solution at every positive time gap. The original earlier slice volume and
original Volterra correction are retained throughout the actual integrals.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open ChartedSpace MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
namespace RicciFlow.Analysis.Heat.Evolving
open HeatParametrix DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [CompactSpace M]
variable [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle I M)]

/-- Every original classical kernel is smoothly valued in the actual
supremum-norm continuous-map space over its earlier pole on each closed
positive-gap later slab. All hypotheses are the original metric and core
hypotheses, with the Euclidean construction lane explicit. -/
theorem IsClassicalHeatKernelCore.compact_family_smooth
    {g : ℝ → SmoothRiemannianMetric I M} {a z : ℝ} {K : KernelFunction M}
    (hK : IsClassicalHeatKernelCore g a z K) (hg : MetricFamilyLocallySmoothOn g a z)
    {s r : ℝ} (hs : s ∈ Icc a z) (hsr : s < r) (hrz : r < z) :
    ∃ U : ℝ → M → C(M, ℝ),
      (∀ t ∈ Icc r z, ∀ x y, U t x y = K x t y s) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, C(M, ℝ)) ∞
        (Function.uncurry U) (Icc r z ×ˢ univ) := by
  obtain ⟨ε, hε, G, hG, he⟩ := exists_contMDiffOn_metric_family_extension a z
    (hs.1.trans hs.2) g hg
  let basis := stdOrthonormalBasis ℝ E
  have hcollar : Icc (a - ε / 2) (z + ε / 2) ⊆ Ioo (a - ε) (z + ε) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨d⟩ := exists_normalParametrixAtlas basis G isOpen_Ioo hG (fun _ _ => 0)
    contMDiffOn_const hcollar
  have hKJ : Icc a z ⊆ Ioo (a - ε / 2) (z + ε / 2) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let N := Module.finrank ℝ E + 4
  have hN : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by
    dsimp only [N]
    rw [Nat.cast_add, Nat.cast_ofNat]
    have hn := Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)
    linarith
  let K₀ := d.kernelFunction basis (g a) G (fun _ _ => 0) N a z
  have hc : IsClassicalHeatKernelCore g a z K₀ :=
    (d.kernelFunction_classical_core basis (g a) G isOpen_Ioo isOpen_Ioo hG hN hKJ
      (Ioo_subset_Icc_self.trans hcollar)).congr_metric (fun t ht => (he t ht).symm)
  obtain ⟨U, hU, hsmooth⟩ := d.correctedKernel_compact_family_smooth basis (g a) G
    isOpen_Ioo isOpen_Ioo hG (fun _ _ => 0) contMDiffOn_const hN hKJ
    (Ioo_subset_Icc_self.trans hcollar) hs hsr hrz
  refine ⟨U, ?_, hsmooth⟩
  intro t ht x y
  exact (hU t ht x y).trans ((hc.unique hK) (x := ((t, x), (s, y)))
    ⟨hs.1, hsr.trans_le ht.1, ht.2⟩).symm

end RicciFlow.Analysis.Heat.Evolving
