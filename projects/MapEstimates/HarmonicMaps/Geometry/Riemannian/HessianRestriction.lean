/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Geometry.Operator.Restriction
import DifferentialGeometry.Bundle.SmoothScalarGerm

/-!
# Hessian restriction with local smoothness

The ambient scalar potential need only be smooth near the evaluation point.
Only its germ is extended; no Sobolev map is extended.
-/
noncomputable section
open Bundle Manifold Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open scoped Manifold Topology ContDiff
namespace DifferentialGeometry.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [I.Boundaryless]

/-- Restricting the metric to an open set preserves the Hessian of a potential
that is smooth on a neighborhood of the evaluation point. -/
theorem hessFun_restrictOpen_of_contMDiffOn (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) {f : M → ℝ} {O : Set M}
    (hO : IsOpen O) (hf : ContMDiffOn I 𝓘(ℝ) ∞ f O)
    (x : U) (hx : (x : M) ∈ O) (v w : TangentSpace I x) :
    hessFun (g.restrictOpen U) (fun y : U => f (y : M)) x v w =
      hessFun g f (x : M) (mfderiv I I (Subtype.val : U → M) x v)
        (mfderiv I I (Subtype.val : U → M) x w) := by
  obtain ⟨F, hF, hnear⟩ := exists_smooth_germ hO hx hf
  have hnearU : (fun y : U => F (y : M)) =ᶠ[𝓝 x] (fun y : U => f (y : M)) :=
    continuous_subtype_val.continuousAt.tendsto.eventually hnear
  rw [← hessFun_congr (g.restrictOpen U) hnearU, ← hessFun_congr g hnear]
  exact hessFun_restrictOpen_of_contMDiff g U F hF x v w

end DifferentialGeometry.Geometry.Operator
end
