/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.ExteriorOneForm
import RicciFlow.Geometry.Hodge.OneFormCommutator
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricDeriv
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.Ricci

/-!
# The exterior-divergence form of the one-form Weitzenböck identity

This uses the actual exterior derivative and covariant divergence. To identify
it with the Hodge Laplacian defined by formal adjoints, one must additionally
prove that the degree-one and degree-two codifferentials are minus divergence,
with the usual factorial normalization of exterior-form inner products.
-/

noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.DifferentialForm
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Bundle

namespace RicciFlow.Geometry.Hodge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

local instance : FiberBundle E (TangentSpace I : M → Type _) :=
  TangentSpace.fiberBundle (I := I) (M := M)

local instance : VectorBundle ℝ E (TangentSpace I : M → Type _) :=
  TangentSpace.vectorBundle (I := I) (M := M)

/-- The exterior derivative and covariant divergence produce precisely the
rough Laplacian minus the Ricci covector action. -/
theorem oneForm_exterior_divergence_identity
    (g : SmoothRiemannianMetric I M)
    (theta : ∀ x : M, TangentSpace I x →L[ℝ] ℝ)
    (htheta : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] ℝ) x (theta x)))
    (x : M) :
    let alpha : Tensor0SField (I := I) (M := M) ∞ 1 :=
      AlternatingSection.toMultilinearSection
        (F := E) (E := (TangentSpace I : M → Type _)) (ofCotangent theta htheta)
    covDiv0SField g (AlternatingSection.toMultilinearSection
      (F := E) (E := (TangentSpace I : M → Type _))
        (exteriorDerivative (ofCotangent theta htheta))) x +
      metricNabla0S g (covDiv0SField g alpha) x =
        roughLap0SField g alpha x -
          covariantEndomorphismAction0S (alpha x) (ricciSharp g x) := by
  intro alpha
  rw [exteriorDerivative_oneForm_tensor g, covDiv0SField_sub]
  apply ContinuousMultilinearMap.ext
  intro z
  have hz : z = fun _ : Fin 1 => z 0 := by
    funext i
    fin_cases i
    rfl
  rw [hz]
  have hc := oneForm_divergence_commutator g alpha x (z 0)
  have hric : covariantEndomorphismAction0S (alpha x) (ricciSharp g x)
      (fun _ : Fin 1 => z 0) = ricciTensor g x (z 0) (cotangentSharp g x (alpha x)) := by
    rw [covariantEndomorphismAction0S_apply, Fin.sum_univ_one]
    have hu : Function.update (fun _ : Fin 1 => z 0) 0 (ricciSharp g x (z 0)) =
        fun _ : Fin 1 => ricciSharp g x (z 0) := by
      funext i
      fin_cases i
      simp
    rw [hu, ← cotangentToDual_apply, ← cotangentSharp_inner, inner_ricciSharp_right]
  change covDiv0SField g (metricNabla0S g alpha) x (fun _ : Fin 1 => z 0) -
      covDiv0SField g
        (Tensor0SField.domDomCongr ∞ (Equiv.swap (0 : Fin 2) 1) (metricNabla0S g alpha)) x
          (fun _ : Fin 1 => z 0) +
        metricNabla0S g (covDiv0SField g alpha) x (fun _ : Fin 1 => z 0) =
      covDiv0SField g (metricNabla0S g alpha) x (fun _ : Fin 1 => z 0) -
        covariantEndomorphismAction0S (alpha x) (ricciSharp g x) (fun _ : Fin 1 => z 0)
  rw [hric]
  linarith

end RicciFlow.Geometry.Hodge
