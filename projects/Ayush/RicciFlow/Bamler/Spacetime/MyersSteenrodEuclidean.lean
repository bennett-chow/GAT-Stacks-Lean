/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Spacetime.MyersSteenrodLocal
import RicciFlow.Geometry.Metric.EuclideanDistance
import DifferentialGeometry.Geometry.Metric.Euclidean
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Myers–Steenrod for Euclidean spaces

Consumers of the local Myers–Steenrod theorem (`RicciFlow.Bamler.Spacetime.MyersSteenrodLocal`)
for the flat metric `euclideanMetric` of a finite-dimensional real inner product space of positive
dimension, whose Riemannian distance is the norm distance (`riemannianEDistOf_euclideanMetric`,
module `RicciFlow.Geometry.Metric.EuclideanDistance`).

- `contDiffOn_and_inner_fderiv_eq_of_dist_eq`: a map between such spaces that preserves the norm
  distances on an open set `U` is `C^∞` on `U` with orthogonal derivative,
  `⟪Df(x) v, Df(x) w⟫ = ⟪v, w⟫`. No continuity or linearity is assumed: smoothness comes from the
  theorem.
- `contDiff_and_inner_fderiv_eq_of_isometry`: the same for global isometries.
- Instances: translations `x ↦ x + a` of `ℝⁿ⁺¹` (`contDiff_add_const_euclideanSpace`) and
  rotations `z ↦ a z`, `|a| = 1`, of the plane `ℂ` (`contDiff_and_inner_fderiv_eq_circle_mul`),
  shown smooth and orthogonal through the theorem.
-/

open Manifold Set
open DifferentialGeometry RicciFlow.Geometry
open scoped ContDiff ENNReal Manifold RealInnerProductSpace

noncomputable section

namespace RicciFlow.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

variable [NeZero (Module.finrank ℝ E)] [NeZero (Module.finrank ℝ F)]

/-- **Myers–Steenrod in Euclidean space.** A map between finite-dimensional real inner product
spaces of positive dimension that preserves distances on an open set `U` is `C^∞` on `U` and its
derivative is orthogonal at every point of `U`. -/
theorem contDiffOn_and_inner_fderiv_eq_of_dist_eq {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : ∀ a ∈ U, ∀ b ∈ U, dist (f a) (f b) = dist a b) :
    ContDiffOn ℝ ∞ f U ∧ ∀ x ∈ U, ∀ v w : E, ⟪fderiv ℝ f x v, fderiv ℝ f x w⟫ = ⟪v, w⟫ := by
  obtain ⟨hsm, hiso⟩ := contMDiffOn_and_inner_mfderiv_eq_of_riemannianEDistOf_eq
    (euclideanMetric (E := E)) (euclideanMetric (E := F)) hU (f := f) (fun a ha b hb => by
      rw [riemannianEDistOf_euclideanMetric, riemannianEDistOf_euclideanMetric, edist_dist,
        edist_dist, hf a ha b hb])
  refine ⟨contMDiffOn_iff_contDiffOn.1 hsm, fun x hx v w => ?_⟩
  have h := hiso x hx v w
  rw [mfderiv_eq_fderiv] at h
  exact h

/-- **Isometries of Euclidean spaces are smooth with orthogonal derivative**, through the local
Myers–Steenrod theorem. -/
theorem contDiff_and_inner_fderiv_eq_of_isometry {f : E → F} (hf : Isometry f) :
    ContDiff ℝ ∞ f ∧ ∀ x v w : E, ⟪fderiv ℝ f x v, fderiv ℝ f x w⟫ = ⟪v, w⟫ := by
  obtain ⟨hsm, hiso⟩ := contDiffOn_and_inner_fderiv_eq_of_dist_eq isOpen_univ
    (fun a _ b _ => hf.dist_eq a b)
  exact ⟨contDiffOn_univ.1 hsm, fun x => hiso x (mem_univ x)⟩

end RicciFlow.Geometry

namespace RicciFlow.Geometry

/-- **Translations of `ℝⁿ⁺¹` are smooth isometries**, through the local Myers–Steenrod theorem. -/
theorem contDiff_add_const_euclideanSpace {n : ℕ} (a : EuclideanSpace ℝ (Fin (n + 1))) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (n + 1)) => x + a) ∧
      ∀ x v w : EuclideanSpace ℝ (Fin (n + 1)),
        ⟪fderiv ℝ (fun x => x + a) x v, fderiv ℝ (fun x => x + a) x w⟫ = ⟪v, w⟫ := by
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  exact contDiff_and_inner_fderiv_eq_of_isometry (isometry_add_right a)

/-- **Rotations of the plane `ℂ` are smooth isometries**, through the local Myers–Steenrod
theorem: for `a` on the unit circle, `z ↦ a z` is `C^∞` with orthogonal derivative. -/
theorem contDiff_and_inner_fderiv_eq_circle_mul (a : Circle) :
    ContDiff ℝ ∞ (fun z : ℂ => (a : ℂ) * z) ∧
      ∀ z v w : ℂ, ⟪fderiv ℝ (fun z : ℂ => (a : ℂ) * z) z v,
        fderiv ℝ (fun z : ℂ => (a : ℂ) * z) z w⟫ = ⟪v, w⟫ := by
  have : NeZero (Module.finrank ℝ ℂ) := ⟨by rw [Complex.finrank_real_complex]; norm_num⟩
  refine contDiff_and_inner_fderiv_eq_of_isometry (Isometry.of_dist_eq fun z w => ?_)
  rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, Circle.norm_coe, one_mul]

end RicciFlow.Geometry
