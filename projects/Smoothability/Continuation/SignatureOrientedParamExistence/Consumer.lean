import Continuation.SignatureOrientedParamExistence.All

/-! Actual nonempty positive parameters for the Euclidean four-model. -/
noncomputable section
open Set Metric DifferentialGeometry Manifold IndexTheory.DeRham
open scoped Manifold ContDiff
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
variable {M : Type} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold 𝓘(ℝ, E₄) ∞ M]
example (o : ManifoldOrientation 𝓘(ℝ, E₄) M 4) (p : M) :
    ∃ (ψ : OrientedBallParam 3 o) (A : (Fin 4 → ℝ) ≃L[ℝ] E₄), ψ.toFun 0 = p ∧
      Metric.closedBall (0 : Fin 4 → ℝ) 4 ⊆ ψ.domain ∧ ψ.IsAffineInChart p A := by
  simpa only [Nat.cast_ofNat, show (3 : ℝ) + 1 = 4 by norm_num] using
    exists_affine_orientedBallParam_of_isInteriorPoint o p BoundarylessManifold.isInteriorPoint
