/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SuperRicciFlowCompactnessClass
import RicciFlow.Bamler.MetricFlow.Intrinsic
import RicciFlow.Geometry.Metric.LengthSpace

/-!
# Intrinsicness of original smooth super Ricci flows

The full smooth flow uses the original distance of `g_t`. Before the greatest
actual time, the terminal-kernel support pair has these same slices by the
original inclusion isometry; at the greatest time its slice is the support of
the distinguished Dirac measure. No identification of the entire terminal
manifold with that singleton is used.
-/

set_option autoImplicit false
open Set DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open DifferentialGeometry.Geometry.Curvature (RealTimeInterval MetricFamilySmoothOn)
open scoped Manifold ContDiff
namespace Bamler.SmoothFlow
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {J : Set ℝ}

/-- Every original smooth slice is intrinsic for its own Riemannian distance. -/
theorem isIntrinsic_evolvingMetricFlowOfSuperRicciFlowOn
    (hJ : J.OrdConnected)
    (hg : ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d,
      MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g)
    (hK : ∀ c ∈ J, ∀ d ∈ J, c ≤ d → IsEvolvingHeatKernel g c d K)
    (hsrf : IsSuperRicciFlowOn g (interior J)) :
    (evolvingMetricFlowOfSuperRicciFlowOn hJ hg hK hsrf).IsIntrinsic := by
  intro t
  exact (g t).isLengthSpace_toPseudoMetricSpace

/-- The terminal-kernel support pair is intrinsic, including its singleton last slice. -/
theorem isIntrinsic_superRicciFlowHeatKernelPair
    (hJ : J.OrdConnected)
    (hg : ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d,
      MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g)
    (hK : ∀ c ∈ J, ∀ d ∈ J, c ≤ d → IsEvolvingHeatKernel g c d K)
    (hsrf : IsSuperRicciFlowOn g (interior J))
    {T : ℝ} (hT : IsGreatest J T) (x₀ : M) :
    (superRicciFlowHeatKernelPair hJ hg hK hsrf hT x₀).flow.IsIntrinsic := by
  intro t
  rcases (hT.2 t.2).lt_or_eq with ht | ht
  · exact IsLengthSpace.of_isometryEquiv
      (superRicciFlowHeatKernelPairSliceIsometry hJ hg hK hsrf hT x₀ t ht).symm
      ((g t).isLengthSpace_toPseudoMetricSpace)
  · obtain ⟨hmem, hsingle⟩ :=
      superRicciFlowHeatKernelPair_hasSingletonSlice hJ hg hK hsrf hT x₀
    have heq : t = ⟨T, hmem⟩ := Subtype.ext ht
    subst t
    exact @isLengthSpace_of_subsingleton _ _ hsingle
end Bamler.SmoothFlow
