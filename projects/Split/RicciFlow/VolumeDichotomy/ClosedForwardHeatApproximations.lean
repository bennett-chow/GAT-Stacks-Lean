/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedForwardHeatLaplacian
import RicciFlow.VolumeDichotomy.ClosedForwardHeatDatumRange
import RicciFlow.VolumeDichotomy.ClosedForwardHeatEvolution
import RicciFlow.Analysis.Heat.Evolving.Kernel

/-! # Actual bounded forward solutions on the prescribed late closed slices -/
noncomputable section
open Set Filter Function DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [ConnectedSpace N]
  [CompactSpace N]

/-- Compact-source heat existence is applied to the genuine zero-extended
data. The same initial modulus works on every sufficiently late row; it is
not a premise about independently chosen solutions or Laplacian bounds. -/
theorem InnerKernelComparison.eventually_closedForward_solutions
    {l H a b : ℝ} (hab : a < b)
    {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {h : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N}
    {Φ : ℕ → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞}
    (cmp : InnerKernelComparison l H g h Φ) (hwin : Icc a b ⊆ Ioo l H)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hh : ∀ j, MetricFamilyLocallySmoothOn (h j) a b)
    {φ : M → ℝ} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ)
    (hφrange : ∀ x, φ x ∈ Icc 0 1)
    {C : Set M} (hC : IsCompact C) (hzero : ∀ x ∉ C, φ x = 0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ j in atTop, ∃ u : ℝ → N → ℝ,
      IsHeatSolution (h j) a b (closedForwardDatum (Φ j) φ) u ∧
      ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry u) (Icc a b ×ˢ univ) ∧
      (∀ t ∈ Icc a b, ∀ y, u t y ∈ Icc 0 1) ∧
      (∀ t ∈ Icc a b, ∀ y, |u t y-closedForwardDatum (Φ j) φ y| ≤ D*(t-a)) := by
  obtain ⟨D, hD, hlate⟩ := cmp.eventually_closedForwardDatum_laplacian_bound
    hab hwin hg hφ hC hzero
  refine ⟨D,hD,?_⟩
  filter_upwards [hlate,cmp.agrees C hC] with j hj hsource
  obtain ⟨V,_,hCV,hVs,_⟩ := hsource
  have hsmooth := closedForwardDatum_contMDiff (Φ j) hφ hC (hCV.trans hVs) hzero
  obtain ⟨K,hK,_⟩ := exists_unique_evolving_heat_kernel a b hab (h j) (hh j)
  refine ⟨kernelEvolution (h j) K a (closedForwardDatum (Φ j) φ), ?_⟩
  exact closedForward_kernel_evolution hK le_rfl hab le_rfl hsmooth
    (closedForwardDatum_mem_Icc (Φ j) zero_le_one hφrange) hj

end RicciFlow.VolumeDichotomy
