/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineRegularFourier
import RicciFlow.VolumeDichotomy.ClosedLineHeatModes

/-! # Gaussian splitting from reproduction of the bounded caloric modes -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff BoundedContinuousFunction ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- On the spatial product, regular later poles and the restricted integral
over regular earlier points suffice to identify every transition on the
original strict past. The horizontal probability is projected at height zero. -/
def ClosedNoncollapsedLimitPresentation.interiorGaussianSplit_of_regular_caloric_modes
    {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h)
    {H : ℝ≥0} (hH : Q.flow.IsHConcentrated H)
    (hd : (closedLimitStrictPast Q full).starMinkowskiDim
      {w | ¬(closedLimitStrictPast Q full).HasLocalDimension w 4} ≤ 2)
    (X : Iio h → Type u) [∀ t, MetricSpace (X t)]
    (e : ∀ t, WithLp 2 (X t × ℝ) ≃ᵢ (closedLimitStrictPast Q full).Slice t)
    (hheat : let F := closedLimitStrictPast Q full
      ∀ s t (hst : s < t) (y : F.Slice t), F.HasLocalDimension ⟨t, y⟩ 4 →
      ∀ (a : X s →ᵇ ℝ) (k θ : ℝ),
        (∫ w in {x | F.HasLocalDimension ⟨s, x⟩ 4}, a (closedLineFactorProjection F X e s w) *
          Real.cos (k * closedLineFactorReal F X e s w - θ) ∂F.kernel s t hst.le y) =
        (∫ x, a x ∂(closedLineZeroSectionProbability F X e s t hst.le
          (closedLineFactorProjection F X e t y) : @Measure (X s) (borel (X s)))) *
          closedLineHeatMode s k θ t (closedLineFactorReal F X e t y)) :
    InteriorGaussianSplit (closedLimitStrictPast Q full) := by
  apply P.interiorGaussianSplit_of_regular_fourier hdim full hH hd X e
  intro F s t hst y hy a k θ
  have h := hheat s t hst y hy a k θ
  rwa [closedLineHeatMode_eq_gaussian (show (s : ℝ) ≤ t from hst.le)] at h

end RicciFlow.VolumeDichotomy
