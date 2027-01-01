/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalSolutionTimeTriangle
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCoreSmoothSolutions
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCompletion
import RicciFlow.Topology.FiberBundle.Hausdorff

/-!
# The moving-earlier-time directional initial trace of the actual heat kernel

The terminal spacetime point stays fixed. The parametrix trace is transferred
to the original kernel by uniqueness on its actual closed time slab.
-/

noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry ChartedSpace
open HeatParametrix DifferentialGeometry.Geometry.Riemannian
open scoped ContDiff Topology Manifold

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

/-- First derivatives of the actual heat propagator converge to those of C1
data as the earlier time approaches the fixed later time. -/
theorem IsEvolvingHeatKernel.tendsto_directional_earlier
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hT : T ∈ Ioc a b) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) 1 φ)
    (x : M) (v : TangentSpace I x) :
    Tendsto (fun s => mvfderiv (I := I) (kernelEvolution g K s φ T) x v)
      (𝓝[Ico a T] T) (𝓝 (mvfderiv (I := I) φ x v)) := by
  let : T2Space (TangentBundle I M) := FiberBundle.totalSpace_t2Space
  obtain ⟨ε, hε, G, hG, he⟩ := exists_contMDiffOn_metric_family_extension a b
    (hT.1.le.trans hT.2) g hg
  let basis := stdOrthonormalBasis ℝ E
  have hcollar : Icc (a - ε / 2) (b + ε / 2) ⊆ Ioo (a - ε) (b + ε) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨d⟩ := exists_normalParametrixAtlas basis G isOpen_Ioo hG (fun _ _ => 0)
    contMDiffOn_const hcollar
  have hKJ : Icc a b ⊆ Ioo (a - ε / 2) (b + ε / 2) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let N := Module.finrank ℝ E + 4
  have hN : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by
    dsimp only [N]
    rw [Nat.cast_add, Nat.cast_ofNat]
    have hn := Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)
    linarith
  let L := d.kernelFunction basis (g a) G (fun _ _ => 0) N a b
  have hc : IsClassicalHeatKernelCore g a b L :=
    (d.kernelFunction_classical_core basis (g a) G isOpen_Ioo isOpen_Ioo hG hN hKJ
      (Ioo_subset_Icc_self.trans hcollar)).congr_metric (fun t ht => (he t ht).symm)
  have hevol (s : ℝ) (hs : s ∈ Ico a T) : kernelEvolution g K s φ T =
      d.continuousDataSolution basis (g a) G (fun _ _ => 0) N a b s T φ := by
    funext y
    have hs' : s ∈ Ico a b := ⟨hs.1, hs.2.trans_le hT.2⟩
    calc
      _ = kernelEvolution g L s φ T y :=
        hc.uniqueContinuousData s hs' φ hφ.continuous _
          (hK.solvesContinuousData s hs' φ hφ.continuous) T ⟨hs.2.le, hT.2⟩ y
      _ = _ := by
        rw [← kernelEvolution_congr_metric (he s ⟨hs.1, hs'.2.le⟩) L φ]
        exact d.kernelEvolution_eq_solution basis (g a) G isOpen_Ioo isOpen_Ioo hG
          (fun _ _ => 0) contMDiffOn_const (lt_trans (by norm_num) hN) hKJ
          (Ioo_subset_Icc_self.trans hcollar) ⟨hs.1, hs'.2.le⟩ ⟨hs.2.le, hT.2⟩
          φ hφ.continuous y
  have ht := d.continuousDataSolution_directional_earlier_trace basis (g a) G
    isOpen_Ioo isOpen_Ioo hG (fun _ _ => 0) contMDiffOn_const
    (lt_trans (by norm_num) hN) hKJ (Ioo_subset_Icc_self.trans hcollar)
    φ hφ ⟨hT.1.le, hT.2⟩ x v
  apply (ht.mono_left (nhdsWithin_mono T Ico_subset_Icc_self)).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [hevol s hs]

end RicciFlow.Analysis.Heat.Evolving
