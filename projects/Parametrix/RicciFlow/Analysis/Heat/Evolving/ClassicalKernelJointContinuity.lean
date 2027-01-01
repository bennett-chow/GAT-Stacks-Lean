/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalClassicalKernelCore
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCoreCongr
import RicciFlow.Geometry.Metric.Family.Extension
import RicciFlow.Analysis.Heat.Evolving.NormalKernelJointObservations

/-!
# Original kernel joint continuity through outer endpoints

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

/-- The original local closed-slab metric hypothesis produces an actual
classical kernel core in the Euclidean model lane. No supplied atlas, common
collar, reference metric or PDE solution is an input. This is a partial
endpoint: it does not assert the missing fields of IsEvolvingHeatKernel, and
the inner-product model hypothesis is explicitly retained. -/
theorem exists_classicalHeatKernelCore_with_joint_continuity
    (g : ℝ → SmoothRiemannianMetric I M) {a z : ℝ} (haz : a ≤ z)
    (hg : MetricFamilyLocallySmoothOn g a z) :
    ∃ K : KernelFunction M, IsClassicalHeatKernelCore g a z K ∧
      ContinuousOn (kernelUncurry K) (kernelDomain M a z) := by
  obtain ⟨ε, hε, G, hG, he⟩ := exists_contMDiffOn_metric_family_extension a z haz g hg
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
  let K := d.kernelFunction basis (g a) G (fun _ _ => 0) N a z
  have hc : IsClassicalHeatKernelCore g a z K :=
    (d.kernelFunction_classical_core basis (g a) G isOpen_Ioo isOpen_Ioo hG hN hKJ
      (Ioo_subset_Icc_self.trans hcollar)).congr_metric (fun t ht => (he t ht).symm)
  exact ⟨K, hc, d.correctedKernel_continuous_joint basis (g a) G isOpen_Ioo isOpen_Ioo hG
    (fun _ _ => 0) contMDiffOn_const (by linarith) hKJ (Ioo_subset_Icc_self.trans hcollar)⟩

/-- Every original classical kernel is jointly continuous in all four
variables, including both outer endpoints, under the original local metric
hypothesis. The Euclidean construction lane remains explicit. -/
theorem IsClassicalHeatKernelCore.continuous_joint
    {g : ℝ → SmoothRiemannianMetric I M} {a z : ℝ} {K : KernelFunction M}
    (hK : IsClassicalHeatKernelCore g a z K) (hg : MetricFamilyLocallySmoothOn g a z) :
    ContinuousOn (kernelUncurry K) (kernelDomain M a z) := by
  by_cases haz : a ≤ z
  · obtain ⟨K₀, hK₀, hc⟩ := exists_classicalHeatKernelCore_with_joint_continuity g haz hg
    exact hc.congr (hK₀.unique hK)
  · intro p hp
    exact (haz (hp.1.trans (hp.2.1.le.trans hp.2.2))).elim

end RicciFlow.Analysis.Heat.Evolving
