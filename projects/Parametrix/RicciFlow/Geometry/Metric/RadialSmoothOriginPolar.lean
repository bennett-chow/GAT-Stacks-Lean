/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RadialSmoothOrigin
import DifferentialGeometry.Geometry.Metric.PolarCoordinates
import DifferentialGeometry.Geometry.Metric.Sphere.Round.Intrinsic

/-! # Actual polar pullback of smooth radial metrics

The first theorem is a Cartesian bilinear evaluation. The second uses the
actual manifold derivative of `euclideanPolarMap`, with the round sphere
metric. Positive radius is essential for the polar description.
-/

noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff InnerProductSpace

namespace DifferentialGeometry.Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Cartesian metric's bilinear polar evaluation. -/
theorem radialOriginBilinearField_polar {A : ℝ → ℝ} (h0 : A 0 = 1)
    {e v w : E} (he : ‖e‖ = 1) (hv : ⟪e, v⟫_ℝ = 0) (hw : ⟪e, w⟫_ℝ = 0)
    {r : ℝ} (hr : 0 < r) (s t : ℝ) :
    radialOriginBilinearField A (r • e) (s • e + r • v) (t • e + r • w) =
      s * t + (r * A (r ^ 2)) ^ 2 * ⟪v, w⟫_ℝ := by
  have hx : r • e ≠ 0 := smul_ne_zero hr.ne' (by
    intro h
    simp [h] at he)
  rw [radialOriginBilinearField_eq_radialBilinearField h0 hx]
  exact radialBilinearField_polar _ he hv hw hr s t

/-- Pullback by the actual polar map, evaluated on actual tangent vectors.
This is stronger than merely rewriting Cartesian bilinear coefficients. -/
theorem radialOriginMetric_polar_pullback [FiniteDimensional ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (h0 : A 0 = 1)
    (hne : ∀ s : ℝ, 0 ≤ s → A s ≠ 0)
    (q : Metric.sphere (0 : E) 1 × ℝ) (hq : 0 < q.2)
    (v w : TangentSpace ((𝓡 n).prod 𝓘(ℝ)) q) :
    (radialOriginMetric A hA h0 hne).inner (euclideanPolarMap q)
      (mfderiv ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ, E) euclideanPolarMap q v)
      (mfderiv ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ, E) euclideanPolarMap q w) =
      (q.2 * A (q.2 ^ 2)) ^ 2 * (roundMetric (E := E) (n := n)).inner q.1 v.1 w.1 +
        v.2 * w.2 := by
  rw [euclideanPolarMap_mfderiv, euclideanPolarMap_mfderiv, radialOriginMetric_inner]
  change radialOriginBilinearField A (q.2 • (q.1 : E))
    (v.2 • (q.1 : E) + q.2 • dIncl q.1 v.1)
    (w.2 • (q.1 : E) + q.2 • dIncl q.1 w.1) = _
  rw [radialOriginBilinearField_polar h0 (norm_eq_of_mem_sphere q.1)
    (dIncl_orth q.1 v.1) (dIncl_orth q.1 w.1) hq, add_comm]
  exact congrArg (fun t : ℝ => (q.2 * A (q.2 ^ 2)) ^ 2 * t + v.2 * w.2)
    (roundMetric_inner q.1 v.1 w.1).symm

end DifferentialGeometry.Geometry.Riemannian
