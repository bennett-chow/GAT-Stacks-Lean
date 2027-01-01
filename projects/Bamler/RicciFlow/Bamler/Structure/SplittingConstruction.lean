/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SplittingIntegral
import RicciFlow.Geometry.Flow.RicciFlow.HeatKernel

/-!
# Splitting normalization with a constructed heat kernel

One kernel is constructed before the splitting functions are quantified.
The gradient bound and the conclusion refer to that same kernel. This is the
normalization lemma on compact slabs of regular times of a canonical Ricci flow.
-/

noncomputable section

open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The first assertion of `Lem_prop_3_strong_splitting`, with kernel existence
discharged for an actual compact connected Ricci flow on a slab of regular times.
The source's real integral is used without an extra finiteness hypothesis. -/
theorem exists_heatKernel_with_strongSplitting_normalization
    {D : RealTimeInterval} {S : PDE.RicciFlow.SolutionOn (I := I) (M := M) D}
    (hS : PDE.RicciFlow.IsSolutionOn S) {T ε r : ℝ}
    (hJ : Icc (splittingStart T ε r) T ⊆ D.regular)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hr : 0 < r) (p : M) :
    ∃ K : KernelFunction M,
      IsEvolvingHeatKernel S.base.metric (splittingStart T ε r) T K ∧
      ∀ (k : ℕ) (y : Fin k → ℝ → M → ℝ),
        (∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i))
          (Icc (splittingStart T ε r) (splittingEnd T ε r) ×ˢ univ)) →
        (∀ i t, t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r) → ∀ x,
          HasDerivWithinAt (fun s ↦ y i s x)
            (sliceLaplacian S.base.metric t (y i t) x)
            (Icc (splittingStart T ε r) (splittingEnd T ε r)) t) →
        (∀ i j, r⁻¹ ^ 2 *
          (∫ t in Icc (splittingStart T ε r) (splittingEnd T ε r),
            ∫ x, |(S.base.metric t).inner x (gradientFun (S.base.metric t) (y i t) x)
              (gradientFun (S.base.metric t) (y j t) x) - (if i = j then 1 else 0)|
              ∂conjugateKernelMeasure S.base.metric K T p t) ≤ ε) →
        ∃ v : Fin k → ℝ,
          IsStrongSplittingMap S.base.metric K T ε r p (fun i t x ↦ y i t x - v i) := by
  obtain ⟨hsd, hdT⟩ := splitting_time_order (T := T) hε₀ hε₁ hr
  obtain ⟨K, hK, _⟩ := hS.exists_unique_heatKernel_on_regular_slab (hsd.trans hdT) hJ
  refine ⟨K, hK, ?_⟩
  intro k y hy hheat hgram
  exact exists_strongSplittingMap_sub_const_of_integral_bound hK
    (hS.smoothMetric.locallySmoothOn_of_subset_regular hJ) le_rfl le_rfl
    hε₀ hε₁ hr p y hy hheat hgram

end RicciFlow.Bamler.Structure
