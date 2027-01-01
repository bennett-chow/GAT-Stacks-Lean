/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelCoreExistence
import RicciFlow.Analysis.Heat.Evolving.NormalSolutionJointSmooth
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelCoreCongr
import RicciFlow.Geometry.Metric.Family.Extension

/-!
# Original solution smoothness fields from local metric hypotheses

The actual constructed solution is jointly smooth at positive times for
continuous data and through the initial time for smooth data. These exact
original consumer fields transfer to every original classical kernel core
by actual solution uniqueness, without assumptions on off-slab metric values.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open ChartedSpace MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
namespace RicciFlow.Analysis.Heat.Evolving
open HeatParametrix DifferentialGeometry.Geometry.Riemannian RicciFlow.Analysis.Parabolic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [CompactSpace M]
variable [NeZero (Module.finrank ℝ E)]

/-- The original local coefficient hypothesis produces an actual classical
core with both exact original joint solution smoothness fields. -/
theorem exists_classicalPotentialKernelCore_with_smooth_solutions
    (g : ℝ → SmoothRiemannianMetric I M) {a z : ℝ} (haz : a ≤ z)
    (hg : MetricFamilyLocallySmoothOn g a z) (Q : ℝ → M → ℝ)
    (hQ : PotentialLocallySmoothOn (I := I) Q a z) :
    ∃ K : KernelFunction M, IsClassicalPotentialKernelCore g Q a z K ∧
      (∀ s ∈ Ico a z, ∀ φ : M → ℝ, Continuous φ →
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (Function.uncurry (kernelEvolution g K s φ)) (Ioc s z ×ˢ univ)) ∧
      (∀ s ∈ Ico a z, ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ φ →
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (Function.uncurry (kernelEvolution g K s φ)) (Icc s z ×ˢ univ)) := by
  let : T2Space (TangentBundle I M) := FiberBundle.totalSpace_t2Space
  obtain ⟨Qext, hQext, heQ⟩ := exists_contMDiff_potential_extension hQ
  obtain ⟨ε, hε, G, hG, he⟩ := exists_contMDiffOn_metric_family_extension a z haz g hg
  let basis := stdOrthonormalBasis ℝ E
  have hcollar : Icc (a - ε / 2) (z + ε / 2) ⊆ Ioo (a - ε) (z + ε) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨d⟩ := exists_normalParametrixAtlas basis G isOpen_Ioo hG Qext
    hQext.contMDiffOn hcollar
  have hKJ : Icc a z ⊆ Ioo (a - ε / 2) (z + ε / 2) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let N := Module.finrank ℝ E + 4
  have hN : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by
    dsimp only [N]
    rw [Nat.cast_add, Nat.cast_ofNat]
    have hn := Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)
    linarith
  let K := d.kernelFunction basis (g a) G Qext N a z
  have hc : IsClassicalPotentialKernelCore g Q a z K :=
    (d.kernelFunction_potential_core basis (g a) G isOpen_Ioo isOpen_Ioo hG
      Qext hQext.contMDiffOn hN hKJ
      (Ioo_subset_Icc_self.trans hcollar)).congr_coefficients
        (fun t ht => (he t ht).symm) (fun t ht => (heQ ht).symm)
  have hevol (s : ℝ) (hs : s ∈ Ico a z) (φ : M → ℝ) (hφ : Continuous φ)
      (t : ℝ) (ht : t ∈ Icc s z) (x : M) :
      kernelEvolution g K s φ t x =
        d.continuousDataSolution basis (g a) G Qext N a z s t φ x := by
    rw [← kernelEvolution_congr_metric (he s ⟨hs.1, hs.2.le⟩) K φ]
    exact d.kernelEvolution_eq_solution basis (g a) G isOpen_Ioo isOpen_Ioo hG
      Qext hQext.contMDiffOn (lt_trans (by norm_num) hN) hKJ
      (Ioo_subset_Icc_self.trans hcollar) ⟨hs.1, hs.2.le⟩ ht φ hφ x
  refine ⟨K, hc, ?_, ?_⟩
  · intro s hs φ hφ
    apply (d.continuousDataSolution_contMDiffOn_positive basis (g a) G
      isOpen_Ioo isOpen_Ioo hG Qext hQext.contMDiffOn hN hKJ
      (Ioo_subset_Icc_self.trans hcollar) ⟨hs.1, hs.2.le⟩ hs.2 φ hφ).congr
    intro p hp
    exact hevol s hs φ hφ p.1 ⟨hp.1.1.le, hp.1.2⟩ p.2
  · intro s hs φ hφ
    apply (d.continuousDataSolution_contMDiffOn_closed basis (g a) G
      isOpen_Ioo isOpen_Ioo hG Qext hQext.contMDiffOn hN hKJ
      (Ioo_subset_Icc_self.trans hcollar) ⟨hs.1, hs.2.le⟩ hs.2 φ hφ).congr
    intro p hp
    exact hevol s hs φ hφ.continuous p.1 hp.1 p.2

/-- Every original classical core satisfies the exact original positive-time
joint solution smoothness field for arbitrary continuous data. -/
theorem IsClassicalPotentialKernelCore.smoothPositiveTimeData_innerProduct
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a z : ℝ} {K : KernelFunction M}
    (hK : IsClassicalPotentialKernelCore g Q a z K) (hg : MetricFamilyLocallySmoothOn g a z)
    (hQ : PotentialLocallySmoothOn (I := I) Q a z)
    (s : ℝ) (hs : s ∈ Ico a z) (φ : M → ℝ) (hφ : Continuous φ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (kernelEvolution g K s φ)) (Ioc s z ×ˢ univ) := by
  obtain ⟨K₀, hK₀, hsm, _⟩ := exists_classicalPotentialKernelCore_with_smooth_solutions g
    (hs.1.trans hs.2.le) hg Q hQ
  apply (hsm s hs φ hφ).congr
  intro p hp
  exact hK₀.uniqueContinuousData s hs φ hφ _ (hK.solvesContinuousData s hs φ hφ)
    p.1 ⟨hp.1.1.le, hp.1.2⟩ p.2

/-- Every original classical core satisfies the exact original smooth-initial
joint solution field, including both original time endpoints. -/
theorem IsClassicalPotentialKernelCore.smoothInitial_innerProduct
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a z : ℝ} {K : KernelFunction M}
    (hK : IsClassicalPotentialKernelCore g Q a z K) (hg : MetricFamilyLocallySmoothOn g a z)
    (hQ : PotentialLocallySmoothOn (I := I) Q a z)
    (s : ℝ) (hs : s ∈ Ico a z) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (kernelEvolution g K s φ)) (Icc s z ×ˢ univ) := by
  obtain ⟨K₀, hK₀, _, hsm⟩ := exists_classicalPotentialKernelCore_with_smooth_solutions g
    (hs.1.trans hs.2.le) hg Q hQ
  apply (hsm s hs φ hφ).congr
  intro p hp
  exact hK₀.uniqueContinuousData s hs φ hφ.continuous _
    (hK.solvesContinuousData s hs φ hφ.continuous) p.1 hp.1 p.2

end RicciFlow.Analysis.Heat.Evolving
