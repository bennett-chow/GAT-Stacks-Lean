/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.GaugeFrame

/-! # Symmetries of the actual gauged metric and frame

Commutation of the coframe correction with the actual derivative propagates
the original metric isometry and the same constant frame action through the
geometric gauge step. No isometry of the new metric is assumed.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Equivariance of the additive correction gives equivariance of its actual
invertible gauge. This is an identity of the given tangent maps. -/
theorem mfderiv_gauge_eq_of_add_correction
    (F : M → M) (φ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (σ : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
    (hφ : ∀ x, (φ x).toContinuousLinearMap = ContinuousLinearMap.id ℝ _ + σ x)
    (hσ : ∀ x v, mfderiv I I F x (σ x v) = σ (F x) (mfderiv I I F x v))
    (x : M) (v : TangentSpace I x) :
    mfderiv I I F x (φ x v) = φ (F x) (mfderiv I I F x v) := by
  have he (y : M) (w : TangentSpace I y) : φ y w = w + σ y w :=
    congrArg (fun f : TangentSpace I y →L[ℝ] TangentSpace I y => f w) (hφ y)
  simp only [he, map_add, hσ]

/-- Commutation of an actual gauge with a derivative also gives commutation
of its inverse. No separate inverse commutation premise is needed. -/
theorem mfderiv_inverse_gauge_eq
    (F : M → M) (φ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (hφ : ∀ x v, mfderiv I I F x (φ x v) = φ (F x) (mfderiv I I F x v))
    (x : M) (v : TangentSpace I x) :
    mfderiv I I F x ((φ x).symm v) = (φ (F x)).symm (mfderiv I I F x v) := by
  apply (φ (F x)).injective
  rw [← hφ, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

/-- A commuting smooth gauge preserves an actual metric isometry. Both
metric tensors and the same derivative are explicit in the conclusion. -/
theorem SmoothRiemannianMetric.gaugeMetric_isometry
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric I M)
    (φ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))))
    (F : M → M)
    (hmetric : ∀ x v w,
      g.inner (F x) (mfderiv I I F x v) (mfderiv I I F x w) = g.inner x v w)
    (hcomm : ∀ x v, mfderiv I I F x (φ x v) = φ (F x) (mfderiv I I F x v))
    (x : M) (v w : TangentSpace I x) :
    (g.gaugeMetric φ hφ).inner (F x) (mfderiv I I F x v) (mfderiv I I F x w) =
      (g.gaugeMetric φ hφ).inner x v w := by
  simp only [gaugeMetric_inner, ← hcomm, hmetric]

/-- The inverse-gauged frame has exactly the same constant derivative action
as the old frame, for the same map. The coefficients need not be orthogonal
for this purely linear identity. -/
theorem mfderiv_inverse_gauge_frame
    {ι : Type*} [Fintype ι]
    (X Y : ι → ∀ x : M, TangentSpace I x)
    (F : M → M) (φ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (hY : ∀ i x, Y i x = (φ x).symm (X i x))
    (hcomm : ∀ x v, mfderiv I I F x (φ x v) = φ (F x) (mfderiv I I F x v))
    (A : ι → ι → ℝ)
    (hAX : ∀ i x, mfderiv I I F x (X i x) = ∑ j, A i j • X j (F x))
    (i : ι) (x : M) :
    mfderiv I I F x (Y i x) = ∑ j, A i j • Y j (F x) := by
  simp only [hY, mfderiv_inverse_gauge_eq F φ hcomm, hAX, map_sum, map_smul]

end DifferentialGeometry
