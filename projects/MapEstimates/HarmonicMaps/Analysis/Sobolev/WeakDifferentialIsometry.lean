/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.LinearIsometryPullback
import HarmonicMaps.Analysis.Sobolev.WeakEnergy

/-! # Orthogonal covariance of actual weak differentials

The actual witness, plane and center transform together, with unchanged radius.
This is one-center frame covariance, not a nonlinear change of center.
-/
open Set Metric MeasureTheory Module
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- The actual differential of the stored isometry pullback witness. -/
theorem weakDifferential_compLinearIsometryEquiv
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (Q : E ≃ₗᵢ[ℝ] E) (x v : E) :
    weakDifferential (fun j => (hu j).compLinearIsometryEquiv (by norm_num) Q) x v =
      weakDifferential hu (Q x) (Q v) := by
  ext j
  rw [weakDifferential_apply_component, weakDifferential_apply_component,
    MemW1pWitness.compLinearIsometryEquiv_weakGrad]
  exact ContinuousLinearMap.adjoint_inner_left _ _ _


end DeGiorgi
end
