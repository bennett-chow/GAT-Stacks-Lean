/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Transformation.PreliminaryContract
import RicciFlow.CheegerJiangNaber.Splitting.CoordinateValue
import RicciFlow.Analysis.LinearAlgebra.InverseEllipsoids
import RicciFlow.CheegerJiangNaber.Necks.Geometry

/-! The remaining geometric coordinate-density contract, separate from the covering proof. -/

noncomputable section
open Set Manifold Matrix WithLp
open scoped Manifold ContDiff ENNReal Matrix.Norms.Operator
namespace CheegerJiangNaber
open DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The remaining geometric coordinate-density input for the covering.
The new center belongs to the same chosen index set, so center retention is
part of the contract. Its displacement is measured by the actual transformed
original coordinates. This is an open property, not an existence theorem. -/
def HasNormalizedCoordinateDensity {g : SmoothRiemannianMetric I M}
    {k : ℕ} (u : Fin k → M → ℝ) (p : M) {ι : Type*}
    (c : ι → M) (ρ : ι → ℝ) {ε : ℝ}
    (F : ∀ i, PositiveNormalizedSplittingFamily g u (c i) (ρ i) ε) : Prop :=
  ∀ w ∈ Metric.ball (coordinateValue u p) (1 / 8),
    (∀ i, w ∉ ((F i).matrix (ρ i)).inverseEllipsoid (coordinateValue u (c i)) (ρ i)) →
    ∀ i S, ρ i ≤ S → S ≤ 1 / 4 →
      w ∈ ((F i).matrix S).inverseEllipsoid (coordinateValue u (c i)) S →
      ∃ j, riemannianEDistOf g (c i) (c j) ≤ ENNReal.ofReal S ∧ ρ j ≤ 2 * S ∧
        ‖((F i).matrix S).toEuclideanLin (w - coordinateValue u (c j))‖ ≤
          (3 * (neckTau (Module.finrank ℝ E) : ℝ)) * S

end CheegerJiangNaber
