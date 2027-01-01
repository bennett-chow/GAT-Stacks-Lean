import Continuation.SignatureHarmonicClasses.All
import Continuation.SignatureUnifiedDeRham.All
import Continuation.SignaturePontryaginCoordinates.NativeIndex
import Continuation.SignatureIntersectionInertia.Inertia

/-! A smooth harmonic representative vanishes exactly when its genuine de Rham class does. -/
noncomputable section
open Manifold DifferentialGeometry IndexTheory
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : (metricHodgeLaplacianTwoForm g o).ker) :
    harmonicTwoFormToDeRham g o α = 0 ↔ α = 0 := by
  constructor
  · intro h
    exact harmonicTwoFormToDeRham_injective g o (h.trans (map_zero _).symm)
  · rintro rfl
    exact map_zero _
