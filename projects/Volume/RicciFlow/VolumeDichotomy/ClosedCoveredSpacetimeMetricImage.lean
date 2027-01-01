/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Metric.Pullback.Local

/-! # The actual product metric transported to its literal chart image

Only the inverse of the given partial diffeomorphism is used. In particular,
this construction does not choose substitute maps or spatial points.
-/
noncomputable section
open Set DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M F K N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold I ∞ M] [IsManifold J ∞ N] [T2Space N] in
/-- The image is the actual target of the specified partial diffeomorphism. -/
def characteristicMetricImageDomain (Φ : PartialDiffeomorph I J M N ∞) :
    TopologicalSpace.Opens N := ⟨Φ.target, Φ.open_target⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold I ∞ M] [IsManifold J ∞ N] [T2Space N] in
private theorem inverse_on_image_isLocalDiffeomorph
    (Φ : PartialDiffeomorph I J M N ∞) :
    IsLocalDiffeomorph J I ∞
      (fun y : characteristicMetricImageDomain Φ => Φ.symm y.val) :=
  isLocalDiffeomorph_restrict_open (characteristicMetricImageDomain Φ)
    (fun y => PartialDiffeomorph.isLocalDiffeomorphAt (I := J) (J := I) (n := ∞) Φ.symm y.2)

/-- Push the original metric to the actual open image by its actual inverse. -/
def characteristicPartialImageMetric (Φ : PartialDiffeomorph I J M N ∞)
    (g : SmoothRiemannianMetric I M) :
    SmoothRiemannianMetric J (characteristicMetricImageDomain Φ) :=
  localPullMetric g (fun y : characteristicMetricImageDomain Φ => Φ.symm y.val)
    (inverse_on_image_isLocalDiffeomorph Φ)

omit [FiniteDimensional ℝ E] in
/-- The exact inverse-map differential formula, with all original maps retained. -/
theorem characteristicPartialImageMetric_inner (Φ : PartialDiffeomorph I J M N ∞)
    (g : SmoothRiemannianMetric I M) (y : characteristicMetricImageDomain Φ)
    (v w : TangentSpace J y) :
    (characteristicPartialImageMetric Φ g).inner y v w =
      g.inner (Φ.symm y.val)
        (mfderiv J I (fun z : characteristicMetricImageDomain Φ => Φ.symm z.val) y v)
        (mfderiv J I (fun z : characteristicMetricImageDomain Φ => Φ.symm z.val) y w) :=
  localPullMetric_inner g _ (inverse_on_image_isLocalDiffeomorph Φ) y v w

end RicciFlow.VolumeDichotomy
