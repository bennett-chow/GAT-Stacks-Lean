import IndexTheory.Hodge.HarmonicHodgeStar
import IndexTheory.Hodge.HodgeLaplacianStarCommutation

/-! # Smooth Green and harmonic projection commute with the actual Hodge star -/
noncomputable section
set_option autoImplicit false
open Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless]

/-- The harmonic projection commutes with complementary-degree smooth Hodge star. -/
theorem smoothHodgeProjection_hodgeStar {n k l : ℕ} (hkl : k+l=n) (hlk : l+k=n)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n)
    (α : DifferentialForm I M k) :
    smoothHodgeProjection g l (metricHodgeStar hkl g o α) =
      metricHodgeStar hkl g o (smoothHodgeProjection g k α) := by
  symm
  apply smoothHodgeProjection_unique g l (metricHodgeStar hkl g o α)
  · exact metricHodgeLaplacian_hodgeStar_eq_zero hkl hlk g o _
      (metricHodgeLaplacian_projection g k α)
  · intro η hη
    rw [← map_sub, metricFormL2Inner_hodgeStar_left hkl hlk]
    rw [smoothHodgeProjection_complement_pairing g k α _
      (metricHodgeLaplacian_hodgeStar_eq_zero hlk hkl g o η hη), mul_zero]

/-- Complementary-degree smooth Green operators commute with the actual Hodge star. -/
theorem smoothHodgeGreen_hodgeStar {n k l : ℕ} (hkl : k+l=n) (hlk : l+k=n)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n)
    (α : DifferentialForm I M k) :
    smoothHodgeGreen g l (metricHodgeStar hkl g o α) =
      metricHodgeStar hkl g o (smoothHodgeGreen g k α) := by
  symm
  apply smoothHodgeGreen_unique g l (metricHodgeStar hkl g o α)
  · rw [metricHodgeLaplacian_hodgeStar hkl hlk, metricHodgeLaplacian_green,
      map_sub, smoothHodgeProjection_hodgeStar hkl hlk]
  · rw [smoothHodgeProjection_hodgeStar hkl hlk, smoothHodgeProjection_green, map_zero]

end IndexTheory
