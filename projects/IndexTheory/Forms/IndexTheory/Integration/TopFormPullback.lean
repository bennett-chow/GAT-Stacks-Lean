import IndexTheory.Integration.TopFormDensity
import IndexTheory.Integration.VolumeFormNaturality
import DifferentialGeometry.Geometry.Metric.Pullback.Cross
import DifferentialGeometry.Tensor.Exterior.Pullback

/-!
# Pullback of metric volume and scalar top-form density

For an orientation-preserving diffeomorphism, the actual differential carries a
positive orthonormal basis for the pulled-back metric to a positive orthonormal
basis for the target metric. This proves volume naturality, and uniqueness of
the scalar top-form coefficient then proves density naturality.
-/

open Bundle Manifold Set Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace IndexTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- Pullback of the canonical fiber volume by the actual manifold differential. -/
theorem metricVolumeFormAt_pullback {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N)
    (oM : DifferentialGeometry.ManifoldOrientation I M n)
    (oN : DifferentialGeometry.ManifoldOrientation J N n)
    (hΦ : Φ.preservesOrientation oM oN) (x : M) :
    (metricVolumeFormAt g oN (Φ x)).compContinuousLinearMap (mfderiv I J Φ x) =
      metricVolumeFormAt (DifferentialGeometry.Diffeomorph.pullbackMetricCross g Φ) oM x := by
  exact metricVolumeFormAt_map (DifferentialGeometry.Diffeomorph.pullbackMetricCross g Φ)
    g oM oN x (Φ x) (Φ.mfderivToContinuousLinearEquiv (by simp) x)
    (fun v w => (DifferentialGeometry.Diffeomorph.pullbackMetricCross_inner g Φ x v w).symm)
    (hΦ x)

variable [Nontrivial F]

/-- Naturality of the actual smooth volume form under an orientation-preserving
manifold diffeomorphism and the canonical pulled-back metric. -/
theorem metricVolumeForm_pullback {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N)
    (oM : DifferentialGeometry.ManifoldOrientation I M n)
    (oN : DifferentialGeometry.ManifoldOrientation J N n)
    (hΦ : Φ.preservesOrientation oM oN) :
    DifferentialGeometry.DifferentialForm.pullback Φ Φ.contMDiff (metricVolumeForm g oN) =
      metricVolumeForm (DifferentialGeometry.Diffeomorph.pullbackMetricCross g Φ) oM := by
  apply ContMDiffSection.ext
  intro x
  rw [DifferentialGeometry.DifferentialForm.pullback_apply, metricVolumeForm_apply,
    metricVolumeForm_apply]
  exact metricVolumeFormAt_pullback g Φ oM oN hΦ x

/-- A top form's scalar density pulls back by composition when the metric is
also pulled back and the diffeomorphism preserves orientation. -/
theorem topFormDensity_pullback {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N)
    (oM : DifferentialGeometry.ManifoldOrientation I M n)
    (oN : DifferentialGeometry.ManifoldOrientation J N n)
    (hΦ : Φ.preservesOrientation oM oN)
    (α : DifferentialGeometry.DifferentialForm J N n) (x : M) :
    topFormDensity (DifferentialGeometry.Diffeomorph.pullbackMetricCross g Φ) oM
        (DifferentialGeometry.DifferentialForm.pullback Φ Φ.contMDiff α) x =
      topFormDensity g oN α (Φ x) := by
  have heq : ∀ y, (DifferentialGeometry.DifferentialForm.pullback Φ Φ.contMDiff α) y =
      topFormDensity g oN α (Φ y) •
        metricVolumeFormAt (DifferentialGeometry.Diffeomorph.pullbackMetricCross g Φ) oM y := by
    intro y
    rw [DifferentialGeometry.DifferentialForm.pullback_apply,
      eq_topFormDensity_smul g oN α (Φ y), ← metricVolumeFormAt_pullback g Φ oM oN hΦ y]
    ext v
    rfl
  exact congrFun (topFormDensity_unique
    (DifferentialGeometry.Diffeomorph.pullbackMetricCross g Φ) oM _ _ heq) x

end IndexTheory
