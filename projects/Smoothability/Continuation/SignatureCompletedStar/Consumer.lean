import Continuation.SignatureCompletedStar.All

/-! Sums over complete eigenspaces agree at any two nonnegative times, including zero. -/
noncomputable section
open DifferentialGeometry Manifold Module.End IndexTheory IndexTheory.Analysis
open IndexTheory.Donaldson IndexTheory.SpinCIndex
open IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
open scoped Manifold ContDiff

namespace Smoothability
local notation "I₄" => 𝓘(ℝ, Model4)
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [IsManifold I₄ ∞ M] [SimplyConnectedSpace M]


example (g : SmoothRiemannianMetric I₄ M) (o : ManifoldOrientation I₄ M 4)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    let b := twoFormCurvatureShiftedResolventEigenbasis g
    let block := fun u (μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap) =>
      ∑ j, inner ℝ (b ⟨μ, j⟩)
        (metricHodgeStarTwoFormL2 g o (twoFormHeatSemigroup g o u (b ⟨μ, j⟩)))
    ∑' μ, block t μ = ∑' μ, block s μ := by
  exact (hasSum_starHeat_native_eigenbasis_blocks g o t ht).tsum_eq.trans
    (hasSum_starHeat_native_eigenbasis_blocks g o s hs).tsum_eq.symm

end Smoothability
