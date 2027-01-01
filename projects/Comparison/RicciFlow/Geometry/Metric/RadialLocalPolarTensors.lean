/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.PolarBall
import RicciFlow.Geometry.Metric.RicciSoliton.RadialLocalTensors
import DifferentialGeometry.Geometry.Metric.Sphere.Round.Intrinsic

/-! # Actual local polar Ricci and Hessian from original Cartesian formulas

The inputs are the actual all-point tensor identities returned by the local
producer. Both tangent slots use the genuine derivative of the bounded polar map.
-/

noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff InnerProductSpace

namespace DifferentialGeometry.Geometry.Riemannian

private theorem polar_bilinear_evaluation
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e u v : E} (he : ‖e‖ = 1) (hu : ⟪e, u⟫_ℝ = 0) (hv : ⟪e, v⟫_ℝ = 0)
    (r a b k h : ℝ) :
    k * ⟪a • e + r • u, b • e + r • v⟫_ℝ +
      h * ⟪r • e, a • e + r • u⟫_ℝ * ⟪r • e, b • e + r • v⟫_ℝ =
      (k + r ^ 2 * h) * a * b + r ^ 2 * k * ⟪u, v⟫_ℝ := by
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hue : ⟪u, e⟫_ℝ = 0 := by rw [real_inner_comm, hu]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hee, hu, hv, hue]
  ring

private theorem radial_ricci_coefficients_polar {A : ℝ → ℝ}
    (hA : ContDiffAt ℝ 2 A 0) (h0 : A 0 = 1) (d s : ℝ) (hne : A s ≠ 0) :
    (radialOriginRadialRmCoeff A s + (d - 2) * radialOriginTangentialRmCoeff A s / A s ^ 2) +
      s * ((d - 2) * radialOriginMixedRmCoeff A s +
        radialOriginQuotient A s * radialOriginRadialRmCoeff A s) / A s ^ 2 =
      (d - 1) * radialOriginRadialRmCoeff A s / A s ^ 2 ∧
    s * (radialOriginRadialRmCoeff A s +
      (d - 2) * radialOriginTangentialRmCoeff A s / A s ^ 2) =
      s * radialOriginRadialRmCoeff A s + (d - 2) * (1 - radialProfileSlope A s ^ 2) := by
  have hQ := mul_radialOriginQuotient h0 s
  have hJ := mul_radialOriginMixedRmCoeff_of_contDiffAt hA h0 s
  have hC0 : radialProfileSlope A 0 = 1 := by simp [radialProfileSlope, h0]
  have hC := mul_radialOriginQuotient hC0 s
  constructor
  · field_simp
    linear_combination (d - 2) * hJ + radialOriginRadialRmCoeff A s * hQ
  · dsimp only [radialOriginTangentialRmCoeff]
    field_simp
    linear_combination (d - 2) * hC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

/-- The actual local polar Ricci pullback follows from the original-profile
Cartesian tensor identity, using the true derivative of the bounded polar map. -/
theorem ricciTensor_polarMapToBall_of_radial_formula
    (A : ℝ → ℝ) (hA : ContDiffAt ℝ 2 A 0) (h0 : A 0 = 1) (R : ℝ)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E)
      (⟨Metric.ball (0 : E) R, Metric.isOpen_ball⟩ : TopologicalSpace.Opens E))
    (hRic : ∀ (x : (⟨Metric.ball (0 : E) R, Metric.isOpen_ball⟩ : TopologicalSpace.Opens E))
      (v w : E),
      let s := ‖(x : E)‖ ^ 2
      let d := (Module.finrank ℝ E : ℝ)
      ricciTensor g x v w =
        (radialOriginRadialRmCoeff A s +
          (d - 2) * radialOriginTangentialRmCoeff A s / A s ^ 2) * ⟪v, w⟫_ℝ +
        ((d - 2) * radialOriginMixedRmCoeff A s +
          radialOriginQuotient A s * radialOriginRadialRmCoeff A s) / A s ^ 2 *
            ⟪(x : E), v⟫_ℝ * ⟪(x : E), w⟫_ℝ)
    (q : polarBallSource E R) (hne : A (q.val.2 ^ 2) ≠ 0)
    (v w : TangentSpace ((𝓡 n).prod 𝓘(ℝ)) q) :
    ricciTensor g (euclideanPolarMapToBall (n := n) R q)
      (mfderiv ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ, E) (euclideanPolarMapToBall (n := n) R) q v)
      (mfderiv ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ, E) (euclideanPolarMapToBall (n := n) R) q w) =
      ((Module.finrank ℝ E : ℝ) - 1) * radialOriginRadialRmCoeff A (q.val.2 ^ 2) /
        A (q.val.2 ^ 2) ^ 2 * v.2 * w.2 +
      (q.val.2 ^ 2 * radialOriginRadialRmCoeff A (q.val.2 ^ 2) +
        ((Module.finrank ℝ E : ℝ) - 2) * (1 - radialProfileSlope A (q.val.2 ^ 2) ^ 2)) *
          (roundMetric (E := E) (n := n)).inner q.val.1 v.1 w.1 := by
  erw [hRic, euclideanPolarMapToBall_mfderiv,
    euclideanPolarMap_mfderiv, euclideanPolarMap_mfderiv]
  simp only [euclideanPolarMapToBall_apply, euclideanPolarMap_norm_of_pos q.property.1]
  simp only [euclideanPolarMap]
  rw [polar_bilinear_evaluation (norm_eq_of_mem_sphere q.val.1)
    (dIncl_orth q.val.1 v.1) (dIncl_orth q.val.1 w.1)]
  obtain ⟨h1, h2⟩ := radial_ricci_coefficients_polar hA h0
    (Module.finrank ℝ E : ℝ) (q.val.2 ^ 2) hne
  rw [← mul_div_assoc, h1, h2]
  erw [roundMetric_inner]

/-- The actual local polar potential Hessian follows from the original-profile
Cartesian identity. The radial slot is the genuine second radial derivative. -/
theorem hessFun_polarMapToBall_of_radial_formula
    (A B : ℝ → ℝ) (h0 : A 0 = 1) (R : ℝ)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E)
      (⟨Metric.ball (0 : E) R, Metric.isOpen_ball⟩ : TopologicalSpace.Opens E))
    (f : C^∞⟮𝓘(ℝ, E),
      (⟨Metric.ball (0 : E) R, Metric.isOpen_ball⟩ : TopologicalSpace.Opens E); ℝ⟯)
    (hHess : ∀ (x : (⟨Metric.ball (0 : E) R, Metric.isOpen_ball⟩ : TopologicalSpace.Opens E))
      (v w : E),
      let s := ‖(x : E)‖ ^ 2
      hessFun g f x v w =
        2 * A s * radialProfileSlope A s * deriv B s * ⟪v, w⟫_ℝ +
          (4 * deriv (deriv B) s + 2 * deriv B s * radialOriginConnectionCoeff A s) *
            ⟪(x : E), v⟫_ℝ * ⟪(x : E), w⟫_ℝ)
    (q : polarBallSource E R) (v w : TangentSpace ((𝓡 n).prod 𝓘(ℝ)) q) :
    hessFun g f (euclideanPolarMapToBall (n := n) R q)
      (mfderiv ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ, E) (euclideanPolarMapToBall (n := n) R) q v)
      (mfderiv ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ, E) (euclideanPolarMapToBall (n := n) R) q w) =
      (2 * deriv B (q.val.2 ^ 2) + 4 * q.val.2 ^ 2 * deriv (deriv B) (q.val.2 ^ 2)) *
        v.2 * w.2 +
      (2 * q.val.2 ^ 2 * A (q.val.2 ^ 2) * radialProfileSlope A (q.val.2 ^ 2) *
        deriv B (q.val.2 ^ 2)) *
          (roundMetric (E := E) (n := n)).inner q.val.1 v.1 w.1 := by
  erw [hHess, euclideanPolarMapToBall_mfderiv,
    euclideanPolarMap_mfderiv, euclideanPolarMap_mfderiv]
  simp only [euclideanPolarMapToBall_apply, euclideanPolarMap_norm_of_pos q.property.1]
  simp only [euclideanPolarMap]
  rw [polar_bilinear_evaluation (norm_eq_of_mem_sphere q.val.1)
    (dIncl_orth q.val.1 v.1) (dIncl_orth q.val.1 w.1)]
  erw [roundMetric_inner]
  have h := mul_radialOriginConnectionCoeff h0 (q.val.2 ^ 2)
  linear_combination 2 * deriv B (q.val.2 ^ 2) * v.2 * w.2 * h

end DifferentialGeometry.Geometry.Riemannian
