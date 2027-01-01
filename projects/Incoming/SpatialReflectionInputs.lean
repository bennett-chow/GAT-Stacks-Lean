/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeStrictDisk

/-! # Interior first derivatives from the two-direction trace -/

noncomputable section

open Filter Set Metric
open DifferentialGeometry.PDE.RicciFlow
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Trace on the specified real two-plane. -/
def spatialPlaneTrace (u : E → ℝ) (z v : E) : ℝ :=
  fderiv ℝ (fderiv ℝ u) z v v +
    fderiv ℝ (fderiv ℝ u) z (Complex.I • v) (Complex.I • v)

/-- Reflected half-disk estimate. The bound is uniform in the
function, with no first derivative input. -/
def SpatialReflection (r M : ℝ) : Prop :=
  0 < r → 0 ≤ M → ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℂ → ℝ,
    (∀ z ∈ closedBall (0 : ℂ) r, ContDiffAt ℝ 2 u z ∧ |u z| ≤ M ∧
      |spatialPlaneTrace u z 1| ≤ M) →
    fderiv ℝ u 0 1 ≤ C

/-- No choice of ambient basis is involved. The trace and size are
bounded only on the indicated ball about the observation point. -/
def SpatialLineGradient (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (r M : ℝ) : Prop :=
  0 < r → 0 ≤ M → ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : E → ℝ) (x : E),
    (∀ z ∈ closedBall x r, ContDiffAt ℝ 2 u z ∧ |u z| ≤ M ∧
      ∀ v : E, ‖v‖ ≤ 1 → |spatialPlaneTrace u z v| ≤ M) →
    ∀ v : E, ‖v‖ ≤ 1 → |fderiv ℝ u x v| ≤ C

/-- Reapply the line estimate to the directional derivative. The
hypothesis differentiates only the two-direction trace. -/
def SpatialLineHessian (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (r M : ℝ) : Prop :=
  0 < r → 0 ≤ M → ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : E → ℝ) (x : E),
    (∀ z ∈ closedBall x (2 * r), ContDiffAt ℝ ∞ u z ∧ |u z| ≤ M ∧
      ∀ v : E, ‖v‖ ≤ 1 → |spatialPlaneTrace u z v| ≤ M ∧
        ∀ w : E, ‖w‖ ≤ 1 → |fderiv ℝ (fun y => spatialPlaneTrace u y v) z w| ≤ M) →
    (∀ v : E, ‖v‖ ≤ 1 → |fderiv ℝ u x v| ≤ C) ∧
      ∀ v w : E, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → |fderiv ℝ (fderiv ℝ u) x v w| ≤ C


end MMPCheck.Projective
end
