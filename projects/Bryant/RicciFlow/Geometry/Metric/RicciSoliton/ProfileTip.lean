/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RadialOriginCurvature
import RicciFlow.Geometry.Operator.EuclideanHessian
import RicciFlow.Geometry.Metric.RicciSoliton.RadialOrigin

/-! # Steady tip constraints derived from actual radial profiles

Origin curvature normalization is produced from the metric profile derivative.
Actual steady solvability remains a hypothesis; this file does not construct a
Bryant solution or infer solvability from finitely many origin coefficients.
-/

noncomputable section
open scoped Manifold ContDiff InnerProductSpace

namespace DifferentialGeometry.Geometry
open Riemannian Curvature Operator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The origin steady equation imposes a relation between the first profile
derivatives. Positive dimension is essential: in dimension zero no such scalar
constraint follows from an identity of bilinear forms. -/
theorem radialOriginMetric_steady_profile_derivatives [Nontrivial E]
    (A B : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (h0 : A 0 = 1) (hne : ∀ s : ℝ, 0 ≤ s → A s ≠ 0)
    (hsol : gradientRicciSoliton (radialOriginMetric A hA h0 hne)
      (radialOriginPotential B hB : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) 0) :
    deriv B 0 = 3 * ((Module.finrank ℝ E : ℝ) - 1) * deriv A 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have h := hsol 0 v v
  change ricciTensor (radialOriginMetric A hA h0 hne) 0 v v +
    hessFun (radialOriginMetric A hA h0 hne) (fun y : E => B (‖y‖ ^ 2)) 0 v v =
      (0 / 2 : ℝ) * (radialOriginMetric A hA h0 hne).inner 0 v v at h
  rw [radialOriginMetric_ricci_zero A hA h0 hne v v,
    hessFun_comp_norm_sq_zero _ hB v v] at h
  have hp : 0 < ⟪v, v⟫_ℝ := real_inner_self_pos.mpr hv
  have hz : (-6 * ((Module.finrank ℝ E : ℝ) - 1) * deriv A 0 + 2 * deriv B 0) *
      ⟪v, v⟫_ℝ = 0 := by nlinarith [h]
  have hc := (mul_eq_zero.mp hz).resolve_right (ne_of_gt hp)
  linarith

/-- Normalizing the profile derivative now produces the scalar normalization
needed by the actual steady scalar-Hessian theorem. -/
theorem radialOriginMetric_steady_hessFun_scalar_of_profile_derivative
    (A B : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (h0 : A 0 = 1) (hne : ∀ s : ℝ, 0 ≤ s → A s ≠ 0)
    (hsol : gradientRicciSoliton (radialOriginMetric A hA h0 hne)
      (radialOriginPotential B hB : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) 0)
    (hdim : Module.finrank ℝ E = 3) (hderiv : deriv A 0 = -(1 / 36 : ℝ)) (v w : E) :
    hessFun (radialOriginMetric A hA h0 hne)
      (fun x => metricScalarAt (radialOriginMetric A hA h0 hne) x) 0 v w =
      -(2 / 9 : ℝ) * ⟪v, w⟫_ℝ :=
  radialOriginMetric_steady_hessFun_scalar A B hA hB h0 hne hsol hdim
    (radialOriginMetric_scalar_zero_eq_one A hA h0 hne hdim hderiv) v w

end DifferentialGeometry.Geometry
