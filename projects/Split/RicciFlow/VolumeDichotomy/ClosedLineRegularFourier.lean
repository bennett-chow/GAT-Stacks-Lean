/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineGaussianMixedModes
import RicciFlow.VolumeDichotomy.ClosedStrongLineRegularGeometry

/-! # Global Gaussian splitting from mixed heat tests on the regular locus -/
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
def ClosedNoncollapsedLimitPresentation.interiorGaussianSplit_of_regular_fourier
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
          (∫ z, Real.cos (k * z - θ) ∂gaussianReal (closedLineFactorReal F X e t y)
            (2 * Real.toNNReal ((t : ℝ) - s)))) :
    InteriorGaussianSplit (closedLimitStrictPast Q full) := by
  let F := closedLimitStrictPast Q full
  let ι : Iio h ⊆ Q.times := by rw [full]; exact Iio_subset_Iic_self
  let μ := Q.conjugate.restrict Q.flow ι
  apply P.interiorGaussianSplit_of_regular_zeroSection hdim full hH hd X e
  intro s t hst y hy
  let S := {x | F.HasLocalDimension ⟨s, x⟩ 4}
  have hfull : ∀ᵐ x ∂F.kernel s t hst.le y, x ∈ S :=
    (closedLine_kernel_absolutelyContinuous_distinguished F μ s t hst y).ae_le
      (P.ae_four_regular_poles hdim full hH hd s)
  have hr := Measure.restrict_eq_self_of_ae_mem (s := S) hfull
  have hrow := closedLine_productRow_eq_of_mixed_gaussian_modes F X e s t hst.le y (by
    intro a k θ
    have htested := hheat s t hst y hy a k θ
    rw [hr] at htested
    exact htested)
  change (F.kernel s t hst.le y).restrict S ≤ _
  rw [hr, hrow]
  exact le_rfl

end RicciFlow.VolumeDichotomy
