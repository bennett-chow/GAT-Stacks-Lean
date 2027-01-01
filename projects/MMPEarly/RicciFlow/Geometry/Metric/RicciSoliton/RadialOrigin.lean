/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RadialSmoothOrigin
import RicciFlow.Geometry.Metric.RicciSoliton.OrthogonalTip

/-! # Actual smooth radial profiles as inputs to the steady tip calculus

Metric and potential symmetries, criticality and Ricci isotropy are outputs.
The last corollary still requires an actual steady equation and scalar
normalization; no singular-ODE or Bryant-model existence is asserted.
-/

noncomputable section
open scoped Manifold ContDiff InnerProductSpace

namespace DifferentialGeometry.Geometry
open Riemannian Curvature Operator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Actual smooth potential from a squared-radius profile. Its additive
constant is unrestricted. -/
def radialOriginPotential (B : ℝ → ℝ) (hB : ContDiff ℝ ∞ B) :
    C^∞⟮𝓘(ℝ, E), E; ℝ⟯ :=
  ⟨fun x => B (‖x‖ ^ 2), (hB.comp (contDiff_norm_sq ℝ)).contMDiff⟩

theorem radialOriginPotential_apply (B : ℝ → ℝ) (hB : ContDiff ℝ ∞ B) (x : E) :
    radialOriginPotential B hB x = B (‖x‖ ^ 2) := rfl

theorem radialOriginPotential_linearIsometryEquiv (B : ℝ → ℝ)
    (hB : ContDiff ℝ ∞ B) (L : E ≃ₗᵢ[ℝ] E) (x : E) :
    radialOriginPotential B hB (L x) = radialOriginPotential B hB x := by
  simp only [radialOriginPotential_apply, L.norm_map]

variable [FiniteDimensional ℝ E]

/-- The actual potential is critical at the origin for every smooth metric;
no radial metric symmetry is needed for this conclusion. -/
theorem gradFun_radialOriginPotential_zero (g : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (B : ℝ → ℝ) (hB : ContDiff ℝ ∞ B) :
    gradFun g (radialOriginPotential B hB) 0 = 0 :=
  gradFun_zero_of_orthogonal_invariant g (radialOriginPotential_linearIsometryEquiv B hB)

/-- Ricci isotropy follows from the constructed metric's actual symmetries.
There is no steady equation or sign claim for the scalar coefficient. -/
theorem radialOriginMetric_ricciTensor_zero_isotropic (A : ℝ → ℝ)
    (hA : ContDiff ℝ ∞ A) (h0 : A 0 = 1) (hne : ∀ s : ℝ, 0 ≤ s → A s ≠ 0) :
    ∃ c : ℝ, ∀ v w : E, ricciTensor (radialOriginMetric A hA h0 hne) 0 v w =
      c * (radialOriginMetric A hA h0 hne).inner 0 v w :=
  exists_ricciTensor_zero_eq_mul_metric_of_orthogonal_invariant _
    (radialOriginMetric_linearIsometryEquiv A hA h0 hne)

/-- The profile constructor discharges both symmetry inputs to the normalized
steady tip theorem. Actual steady solvability and scalar normalization remain
explicit hypotheses. -/
theorem radialOriginMetric_steady_hessFun_scalar
    (A B : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (h0 : A 0 = 1) (hne : ∀ s : ℝ, 0 ≤ s → A s ≠ 0)
    (hsol : gradientRicciSoliton (radialOriginMetric A hA h0 hne)
      (radialOriginPotential B hB : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) 0)
    (hdim : Module.finrank ℝ E = 3)
    (hscalar : metricScalarAt (radialOriginMetric A hA h0 hne :
      SmoothRiemannianMetric 𝓘(ℝ, E) E) 0 = 1) (v w : E) :
    hessFun (radialOriginMetric A hA h0 hne)
      (fun x => metricScalarAt (radialOriginMetric A hA h0 hne) x) 0 v w =
      -(2 / 9 : ℝ) * ⟪v, w⟫_ℝ := by
  rw [← radialOriginMetric_inner_zero A hA h0 hne v w]
  exact steadySoliton_hessFun_scalar_of_normalized_orthogonal_invariant hsol
    (radialOriginMetric_linearIsometryEquiv A hA h0 hne)
    (radialOriginPotential_linearIsometryEquiv B hB) hdim hscalar v w

end DifferentialGeometry.Geometry
