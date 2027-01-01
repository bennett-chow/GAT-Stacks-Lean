/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetricField
import DifferentialGeometry.Geometry.Operator.Gradient.CotangentSharpSmoothness
import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.Basic
import DifferentialGeometry.Geometry.Operator.DirectionalDerivative

/-! Raising a smooth covector field with the actual metric preserves
smoothness and gives the geometric directional action on functions. -/

noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Metric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The metric musical isomorphism applied to actual smooth covector
fields, bundled as a real linear map into smooth tangent fields. -/
def covectorSharp (g : SmoothRiemannianMetric I M) :
    Tensor0SField (I := I) (M := M) ∞ 1 →ₗ[ℝ]
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ where
  toFun A := ⟨fun x => cotangentSharp g x (A x),
    cotangentSharp_gen_contMDiff_total g
      (fun p j => cotangentSection_chartComponent_contMDiffOn A p j)⟩
  map_add' A B := by
    apply ContMDiffSection.ext
    intro x
    exact (cotangentSharpLinear g x).map_add (A x) (B x)
  map_smul' c A := by
    apply ContMDiffSection.ext
    intro x
    exact (cotangentSharpLinear g x).map_smul c (A x)

/-- Pointwise evaluation is the usual metric raising of the covector. -/
theorem covectorSharp_apply (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) ∞ 1) (x : M) :
    covectorSharp g A x = cotangentSharp g x (A x) := rfl

/-- The raised covector acts on a function by pairing with its differential. -/
theorem tangentSectionAction_covectorSharp (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) ∞ 1) (h : C^∞⟮I, M; ℝ⟯) (x : M) :
    tangentSectionAction (covectorSharp g A) h x =
      inner0S g x 1 (A x) (duSec h h.contMDiff x) := by
  rw [inner0S_symm, inner0S_one_eq_eval_sharp_right, cotangentToDual_apply,
    duSec_apply, differential1FormFun_apply_eq_mvfderiv]
  rfl

end RicciFlow.Geometry.Metric
