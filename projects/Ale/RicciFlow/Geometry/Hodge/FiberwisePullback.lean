/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Tensor.Exterior.Defs
import DifferentialGeometry.Tensor.Alternating.BundleCompSmooth

/-! # Actual fiberwise pullback of a smooth form

A smooth bundle endomorphism acts on all input slots of the actual form.
It need not be a differential of a base map or invertible.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Precompose every slot of an actual smooth differential form with a
smooth tangent bundle endomorphism, over the identity on the base. -/
def fiberwisePullback {k : ℕ} (α : DifferentialForm I M k)
    (A : Cₛ^∞⟮I; E →L[ℝ] E,
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)⟯) : DifferentialForm I M k where
  toFun x := (α x).compContinuousLinearMap (A x)
  contMDiff_toFun := α.contMDiff.alternating_bundle_comp A.contMDiff

theorem fiberwisePullback_apply {k : ℕ} (α : DifferentialForm I M k)
    (A : Cₛ^∞⟮I; E →L[ℝ] E,
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)⟯)
    (x : M) (v : Fin k → TangentSpace I x) :
    fiberwisePullback α A x v = α x (fun i => A x (v i)) := rfl

end DifferentialGeometry.DifferentialForm
