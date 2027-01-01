/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian

/-! # The Hessian evaluated on a smooth vector field -/

set_option autoImplicit false
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Operator
variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Differentiate the directional derivative and subtract the connection term. -/
theorem hessFun_apply_field
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (Y : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (x : M) (v : TangentSpace I x) :
    hessFun g f x v (Y x) =
      mvfderiv I (fun p => mvfderiv I f p (Y p)) x v -
        mvfderiv I f x ((LeviCivita g) Y x v) := by
  rw [hessFun_eq_abstract g hf]
  have hpair := cotangentCov_dualPairing (LeviCivita g)
    ((cotangentCov_mvfderiv_smooth hf x).mdifferentiableAt (by simp))
    Y.mdifferentiableAt v
  exact (eq_sub_iff_add_eq).mpr hpair.symm

end DifferentialGeometry.Geometry.Operator
