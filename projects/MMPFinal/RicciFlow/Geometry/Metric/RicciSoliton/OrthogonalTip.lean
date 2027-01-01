/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Curvature.OrthogonalInvariance
import RicciFlow.Geometry.Operator.Gradient.Even
import RicciFlow.Geometry.Metric.RicciSoliton.ScalarMaximum

/-! # Normalized steady tips from actual orthogonal symmetry

This closes the symmetry-to-Hessian implication for an actual metric and
potential on a three-dimensional Euclidean space. Constructing an actual
normalized Bryant soliton remains a separate existence problem.
-/

noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry
open Curvature Operator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- An actual normalized steady soliton on a three-dimensional vector space,
with its standard orthogonal metric and potential symmetries, has the exact
negative scalar Hessian at the origin. Neither Ricci isotropy nor potential
criticality is an input. -/
theorem steadySoliton_hessFun_scalar_of_normalized_orthogonal_invariant
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) E} {f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯}
    (hsol : gradientRicciSoliton g f 0)
    (hg : ∀ A : E ≃ₗᵢ[ℝ] E, ∀ x v w : E,
      g.inner (A x) (A v) (A w) = g.inner x v w)
    (hf : ∀ A : E ≃ₗᵢ[ℝ] E, ∀ x : E, f (A x) = f x)
    (hdim : Module.finrank ℝ E = 3) (hscalar : metricScalarAt g 0 = 1)
    (v w : E) : hessFun g (fun x => metricScalarAt g x) 0 v w =
      -(2 / 9 : ℝ) * g.inner 0 v w := by
  exact steadySoliton_hessFun_scalar_of_normalized_isotropic_critical hsol
    (gradFun_zero_of_orthogonal_invariant g hf) hdim hscalar
    (exists_ricciTensor_zero_eq_mul_metric_of_orthogonal_invariant g hg) v w

end DifferentialGeometry.Geometry
