/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Geometry.Operator.Hessian.Affine

/-! # Literal spatial jets of the actual age potential

The time-dependent additive calibration is spatially constant. These
identities convert the actual source commutator to the original scalar
and tensor defects, without altering its kernel or calibration.
-/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The actual affine age potential has precisely the scaled spatial
gradient and Hessian, for any value of its spatially constant offset. -/
theorem closedTangent_age_potential_spatial_jets
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (τ C : ℝ) (x : M) :
    gradientFun g (fun y => C+τ*f y) x = τ • gradientFun g f x ∧
      hessTensorAt g (fun y => C+τ*f y) x = τ • hessTensorAt g f x := by
  have hsf : ContMDiff I 𝓘(ℝ) ∞ (fun y => τ*f y) := contMDiff_const.mul hf
  constructor
  · rw [gradientFun_add g mdifferentiableAt_const ((hsf x).mdifferentiableAt (by simp)),
      gradientFun_const,zero_add]
    change gradientFun g (τ • f) x = τ • gradientFun g f x
    exact gradientFun_const_smul g τ ((hf x).mdifferentiableAt (by simp))
  · have heq : (fun y => C+τ*f y) = (fun y => τ*f y+C) := funext fun _ => add_comm _ _
    rw [heq,hessTensorAt_add_const g hsf C x,hessTensorAt_const_mul]

/-- The tensor in the literal age-potential commutator is exactly the age
times the normalized original soliton defect, with its true metric term. -/
theorem closedTangent_age_potential_tensor_eq
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {τ : ℝ} (hτ : τ ≠ 0) (C : ℝ) (x : M) :
    τ • metricRicciAt g x+hessTensorAt g (fun y => C+τ*f y) x-
        (1/2 : ℝ) • metricTensor0S g x =
      τ • (metricRicciAt g x+hessTensorAt g f x-(1/(2*τ)) • metricTensor0S g x) := by
  rw [(closedTangent_age_potential_spatial_jets g hf τ C x).2]
  have hc : τ*(1/(2*τ)) = (1/2 : ℝ) := by field_simp [hτ]
  rw [smul_sub,smul_add,smul_smul,hc]

/-- The scalar commutator itself is the literal age times the weighted
Laplacian of the forward heat test, with no calibration remainder. -/
theorem closedTangent_age_potential_commutator_eq
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (u : M → ℝ) (τ C : ℝ) (x : M) :
    τ*laplacian (LeviCivita g) g u x-
        g.inner x (gradientFun g (fun y => C+τ*f y) x) (gradientFun g u x) =
      τ*(laplacian (LeviCivita g) g u x-g.inner x (gradientFun g f x) (gradientFun g u x)) := by
  rw [(closedTangent_age_potential_spatial_jets g hf τ C x).1]
  simp only [map_smul,smul_apply,smul_eq_mul]
  ring

end RicciFlow.VolumeDichotomy
