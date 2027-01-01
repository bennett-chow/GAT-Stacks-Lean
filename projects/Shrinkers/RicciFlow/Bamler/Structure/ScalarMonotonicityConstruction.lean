/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostScalarMonotonicity
import RicciFlow.Geometry.Flow.RicciFlow.HeatKernel
import RicciFlow.Analysis.Heat.Evolving.CompactKernel

/-! # Scalar almost monotonicity for the constructed conjugate kernel -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The scalar almost-monotonicity proposition for the canonical kernel
constructed from a compact Ricci flow on a regular-time slab. -/
theorem compactHeatKernel_scalar_almost_monotonicity
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a T : ℝ} (haT : a < T) (hJ : Icc a T ⊆ J.regular) :
    let hg := hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
    let K := compactHeatKernel S.base.metric haT hg
    ∀ (δ ε r Y : ℝ) (p : M),
      IsAlmostSelfsimilar S K T δ r p → a ≤ splittingStart T δ r →
      0 < ε →
      δ ≤ scalarAlmostMonotonicityThreshold (Module.finrank ℝ E) Y ε →
      -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p →
    ∀ t₁ ∈ Icc (splittingStart T ε r) (splittingEnd T ε r),
    ∀ t₂ ∈ Icc (splittingStart T ε r) (splittingEnd T ε r), t₁ ≤ t₂ →
      (∫ x, (T - t₁) * metricScalarAt (S.base.metric t₁) x
        ∂conjugateKernelMeasure S.base.metric K T p t₁) ≤
      (∫ x, (T - t₂) * metricScalarAt (S.base.metric t₂) x
        ∂conjugateKernelMeasure S.base.metric K T p t₂) + ε := by
  let hg := hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hK := isEvolvingHeatKernel_compactHeatKernel S.base.metric haT hg
  dsimp only
  intro δ ε r Y p hself ha hε hsmall hanchor t₁ ht₁ t₂ ht₂ horder
  exact hself.integral_tau_scalar_le_add_epsilon hS hK hg ha le_rfl
    (Ioo_subset_Icc_self.trans hJ) (hJ.trans J.regular_subset) hε hsmall hanchor
    ht₁ ht₂ horder

end RicciFlow.Bamler.Structure
