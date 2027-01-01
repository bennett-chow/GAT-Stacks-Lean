/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.Orthogonal.Matrix
import RicciFlow.Geometry.LieGroup.Orthogonal.Immersion
import DifferentialGeometry.Geometry.Metric.Euclidean
import DifferentialGeometry.Geometry.Metric.Pullback.Local

/-! # The Frobenius Riemannian metric on the actual orthogonal Lie group

The metric is the pullback of the Euclidean metric on all matrix entries by the
actual smooth immersion. Thus its normalization is exactly the restriction of
the matrix Frobenius inner product, independently of the Cayley chart scale.
-/

noncomputable section
open Function Manifold DifferentialGeometry
open scoped Matrix.Norms.L2Operator Manifold ContDiff

namespace LinearIsometryEquiv
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Endomorphisms expressed as the Euclidean vector of their matrix entries. -/
def frobeniusCoordinateEquiv :
    (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) ≃L[ℝ] EuclideanSpace ℝ (n × n) :=
  (Matrix.euclideanCLMEquiv (n := n)).symm.trans Matrix.frobeniusEuclideanEquiv

/-- Matrix-entry embedding of the existing orthogonal Lie-group manifold. -/
def frobeniusCoordinates (U : EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n) :
    EuclideanSpace ℝ (n × n) := frobeniusCoordinateEquiv (U : _ →L[ℝ] _)

theorem contMDiff_frobeniusCoordinates :
    ContMDiff
      𝓘(ℝ, skewAdjoint.submodule ℝ (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n))
      𝓘(ℝ, EuclideanSpace ℝ (n × n)) ∞ (frobeniusCoordinates (n := n)) :=
  (frobeniusCoordinateEquiv (n := n)).toContinuousLinearMap.contMDiff.comp
    contMDiff_toContinuousLinearMap

set_option backward.isDefEq.respectTransparency false in
theorem mfderiv_frobeniusCoordinates
    (U : EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n) :
    mfderiv
      𝓘(ℝ, skewAdjoint.submodule ℝ (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n))
      𝓘(ℝ, EuclideanSpace ℝ (n × n)) frobeniusCoordinates U =
      (frobeniusCoordinateEquiv (n := n)).toContinuousLinearMap.comp
        (mfderiv
          𝓘(ℝ, skewAdjoint.submodule ℝ (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n))
          𝓘(ℝ, EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n)
          (fun V : EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n =>
            (V : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n)) U) := by
  exact ((frobeniusCoordinateEquiv (n := n)).toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.comp
    U ((contMDiff_toContinuousLinearMap (E := EuclideanSpace ℝ n) (n := ∞)).mdifferentiableAt
      (by simp)).hasMFDerivAt).mfderiv

theorem injective_mfderiv_frobeniusCoordinates
    (U : EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n) :
    Function.Injective (mfderiv
      𝓘(ℝ, skewAdjoint.submodule ℝ (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n))
      𝓘(ℝ, EuclideanSpace ℝ (n × n)) frobeniusCoordinates U) := by
  rw [mfderiv_frobeniusCoordinates]
  exact frobeniusCoordinateEquiv.injective.comp (injective_mfderiv_toCLM U)

/-- The Riemannian metric induced by the unscaled Frobenius inner product. -/
def frobeniusMetric : SmoothRiemannianMetric
    𝓘(ℝ, skewAdjoint.submodule ℝ (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n))
    (EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n) :=
  euclideanMetric.pullbackOfImmersion frobeniusCoordinates contMDiff_frobeniusCoordinates
    injective_mfderiv_frobeniusCoordinates

/-- The metric is measured by the actual matrix-entry differential, with no
factor coming from Cayley coordinates. -/
theorem frobeniusMetric_inner
    (U : EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n)
    (v w : TangentSpace
      𝓘(ℝ, skewAdjoint.submodule ℝ (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n)) U) :
    frobeniusMetric.inner U v w = inner ℝ
      (show EuclideanSpace ℝ (n × n) from mfderiv
        𝓘(ℝ, skewAdjoint.submodule ℝ (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n))
        𝓘(ℝ, EuclideanSpace ℝ (n × n)) frobeniusCoordinates U v)
      (show EuclideanSpace ℝ (n × n) from mfderiv
        𝓘(ℝ, skewAdjoint.submodule ℝ (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n))
        𝓘(ℝ, EuclideanSpace ℝ (n × n)) frobeniusCoordinates U w) := by
  rw [frobeniusMetric, SmoothRiemannianMetric.pullbackOfImmersion_inner, euclideanMetric_inner]
  rfl

@[simp]
theorem frobeniusCoordinates_orthogonalLinearIsometryEquiv
    (U : Matrix.orthogonalGroup n ℝ) :
    frobeniusCoordinates (Matrix.orthogonalLinearIsometryEquiv U) =
      Matrix.frobeniusEuclideanEquiv (U : Matrix n n ℝ) := by
  simp only [frobeniusCoordinates, frobeniusCoordinateEquiv,
    ContinuousLinearEquiv.trans_apply, Matrix.orthogonalLinearIsometryEquiv_toCLM,
    ← Matrix.euclideanCLMEquiv_apply, ContinuousLinearEquiv.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
/-- Intrinsic speed for the induced metric is exactly ambient Euclidean
matrix-entry speed. -/
theorem sqrt_frobeniusMetric_velocity_eq_norm_deriv
    {γ : ℝ → EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ)
      𝓘(ℝ, skewAdjoint.submodule ℝ (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n)) γ t) :
    Real.sqrt (frobeniusMetric.inner (γ t) (mfderiv
      𝓘(ℝ, ℝ)
      𝓘(ℝ, skewAdjoint.submodule ℝ (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n)) γ t 1)
      (mfderiv 𝓘(ℝ, ℝ)
        𝓘(ℝ, skewAdjoint.submodule ℝ (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n)) γ t 1)) =
      ‖deriv (frobeniusCoordinates ∘ γ) t‖ := by
  have hc := ((contMDiff_frobeniusCoordinates (n := n)).mdifferentiableAt
    (x := γ t) (by simp)).hasMFDerivAt.comp t hγ.hasMFDerivAt
  have hd := (hasMFDerivAt_iff_hasFDerivAt.mp hc).hasDerivAt.deriv
  rw [hd, frobeniusMetric_inner]
  change Real.sqrt (inner ℝ _ _) = ‖_‖
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rfl

end LinearIsometryEquiv
