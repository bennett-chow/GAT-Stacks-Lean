/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.ExteriorOneForm
import RicciFlow.Geometry.Operator.CovariantGreen
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricCongr

/-!
# The formal adjoint from two-forms to one-forms

The usual two-form inner product is one half of the all-covariant tensor
inner product. With this normalization, minus covariant divergence is the
formal adjoint of the actual exterior derivative of a smooth one-form.
-/

noncomputable section
open Bundle MeasureTheory DifferentialGeometry DifferentialGeometry.DifferentialForm
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Hodge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : FiberBundle E (TangentSpace I : M → Type _) :=
  TangentSpace.fiberBundle (I := I) (M := M)

private local instance : VectorBundle ℝ E (TangentSpace I : M → Type _) :=
  TangentSpace.vectorBundle (I := I) (M := M)

/-- Antisymmetrization contributes a factor of two when paired with a
two-form using the full tensor contraction. -/
theorem inner0S_antisymmetrization_twoForm (g : SmoothRiemannianMetric I M)
    (x : M) (A : Tensor0SSpace 2 I x)
    (beta : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    inner0S g x 2 (A - A.domDomCongr (Equiv.swap (0 : Fin 2) 1))
      beta.toContinuousMultilinearMap =
        2 * inner0S g x 2 A beta.toContinuousMultilinearMap := by
  classical
  let B : Tensor0SSpace 2 I x := beta.toContinuousMultilinearMap
  have hb : B.domDomCongr (Equiv.swap (0 : Fin 2) 1) = (-1 : ℝ) • B := by
    apply ContinuousMultilinearMap.ext
    intro z
    change beta (z ∘ Equiv.swap (0 : Fin 2) 1) = (-1 : ℝ) * beta z
    rw [neg_one_mul]
    exact beta.toAlternatingMap.map_swap z (by decide : (0 : Fin 2) ≠ 1)
  obtain ⟨basis, horth⟩ := exists_orthonormal_basis (I := I) g x
  have hi := inner0S_domDomCongr g x basis
    (metricInverseInBasis_of_orthonormal g basis horth)
    (Equiv.swap (0 : Fin 2) 1) A B
  rw [hb, inner0S_smul_right] at hi
  change inner0S g x 2 (A - A.domDomCongr (Equiv.swap (0 : Fin 2) 1)) B =
    2 * inner0S g x 2 A B
  rw [inner0S_sub_left]
  linarith

variable [I.Boundaryless] [T2Space M]

/-- The exterior two-form pairing of `d theta` equals the tensor pairing
of the covariant derivative with the alternating test tensor. -/
theorem exteriorDerivative_oneForm_pairing
    (g : SmoothRiemannianMetric I M)
    (theta : ∀ x : M, TangentSpace I x →L[ℝ] ℝ)
    (htheta : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] ℝ) x (theta x)))
    (beta : DifferentialForm I M 2) (x : M) :
    let alpha : Tensor0SField (I := I) (M := M) ∞ 1 :=
      AlternatingSection.toMultilinearSection
        (F := E) (E := (TangentSpace I : M → Type _)) (ofCotangent theta htheta)
    (1 / 2 : ℝ) * inner0S g x 2
      (AlternatingSection.toMultilinearSection
        (F := E) (E := (TangentSpace I : M → Type _))
          (exteriorDerivative (ofCotangent theta htheta)) x)
      (beta x).toContinuousMultilinearMap =
        inner0S g x 2 (metricNabla0S g alpha x) (beta x).toContinuousMultilinearMap := by
  intro alpha
  rw [exteriorDerivative_oneForm_tensor g]
  change (1 / 2 : ℝ) * inner0S g x 2
    (metricNabla0S g alpha x - (metricNabla0S g alpha x).domDomCongr
      (Equiv.swap (0 : Fin 2) 1)) (beta x).toContinuousMultilinearMap = _
  rw [inner0S_antisymmetrization_twoForm]
  ring

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The formal-adjoint identity for the exterior derivative from one-forms
to two-forms on a closed manifold, with the usual two-form normalization. -/
theorem integral_exteriorDerivative_oneForm_pairing [CompactSpace M]
    (g : SmoothRiemannianMetric I M)
    (theta : ∀ x : M, TangentSpace I x →L[ℝ] ℝ)
    (htheta : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] ℝ) x (theta x)))
    (beta : DifferentialForm I M 2) :
    let alpha : Tensor0SField (I := I) (M := M) ∞ 1 :=
      AlternatingSection.toMultilinearSection
        (F := E) (E := (TangentSpace I : M → Type _)) (ofCotangent theta htheta)
    let B : Tensor0SField (I := I) (M := M) ∞ 2 :=
      AlternatingSection.toMultilinearSection
        (F := E) (E := (TangentSpace I : M → Type _)) beta
    (∫ x, (1 / 2 : ℝ) * inner0S g x 2
      (AlternatingSection.toMultilinearSection
        (F := E) (E := (TangentSpace I : M → Type _))
          (exteriorDerivative (ofCotangent theta htheta)) x) (B x)
      ∂riemannianVolumeMeasure (I := I) (M := M) g) =
      -(∫ x, inner0S g x 1 (alpha x) (covDiv0SField g B x)
        ∂riemannianVolumeMeasure (I := I) (M := M) g) := by
  intro alpha B
  calc
    _ = ∫ x, inner0S g x 2 (metricNabla0S g alpha x) (B x)
        ∂riemannianVolumeMeasure (I := I) (M := M) g := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact exteriorDerivative_oneForm_pairing g theta htheta beta x
    _ = _ := integral_metricNabla_eq_neg_covDiv g alpha B

end RicciFlow.Geometry.Hodge
