/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicScaleEndpoints

/-!
# The half-ball singular scale of a splitting map

Definition 1.30 at a point of the unit ball uses the original map on the
radius-two ball. Completeness gives compactness of the observation region.
-/

noncomputable section

open Manifold Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

open Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

omit [ConnectedSpace M] in
/-- The closure of any finite-radius Riemannian ball is compact. -/
theorem RiemannianMetricComplete.isCompact_closure_ball {g : SmoothRiemannianMetric I M}
    (hg : RiemannianMetricComplete g) (x : M) (r : ℝ) :
    IsCompact (closure (riemannianBallOf g x r)) := by
  apply (hg.closedEBall_isCompact x r).of_isClosed_subset isClosed_closure
  apply closure_minimal _ (hg.closedEBall_isCompact x r).isClosed
  exact fun y hy => (show riemannianEDistOf g x y < ENNReal.ofReal r from hy).le

/-- The singular scale at a center of the unit ball, using the splitting
tolerance and the Laplacians of the map's positive-degree prefixes. -/
def IsComponentSplittingOnBall.singularScale {g : SmoothRiemannianMetric I M}
    {k : ℕ} {u : Fin k → M → ℝ} {p x : M} {δ : ℝ}
    (hu : IsComponentSplittingOnBall g u p 2 δ) (hg : RiemannianMetricComplete g)
    (hx : x ∈ riemannianBallOf g p 1) : ℝ :=
  harmonicMapSingularScale g u x δ (1 / 2) (hg.isCompact_closure_ball x (1 / 2))
    (hu.harmonic_near_halfBall hx)

end DifferentialGeometry
