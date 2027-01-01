/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Hessian.Affine
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Scaling

/-! # Hessian errors of differences of time-weighted potentials -/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Connection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- The Hessian identity in Bamler III `Cl_bounds_zi`. The constant offset
may be the entropy correction; no flow or kernel assumptions are needed
for this intrinsic spatial identity. -/
theorem hessTensorAt_potential_difference_eq
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    {τ σ : ℝ} (hτ : τ ≠ 0) (hσ : σ ≠ 0) (c : ℝ) (x : M) :
    hessTensorAt g (fun y => τ * f y - σ * h y + c) x =
      τ • (metricRicciAt g x + hessTensorAt g f x -
        (1 / (2 * τ)) • metricTensor0S g x) -
      σ • (metricRicciAt g x + hessTensorAt g h x -
        (1 / (2 * σ)) • metricTensor0S g x) + (σ - τ) • metricRicciAt g x := by
  have he : (fun y => τ * f y - σ * h y + c) =
      (fun y => τ * f y + (-σ) * h y + c) := by
    funext y
    ring
  rw [he, hessTensorAt_affine_combination g hf hh]
  ext V
  simp only [smul_apply, add_apply, sub_apply, smul_eq_mul]
  field_simp [hτ, hσ]
  ring

/-- The potential-difference Hessian energy is controlled by the two
shrinking-soliton defects and a Ricci term proportional to the squared
difference of backward times. -/
theorem normSq_hessTensorAt_potential_difference_le
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    {τ σ : ℝ} (hτ : τ ≠ 0) (hσ : σ ≠ 0) (c : ℝ) (x : M) :
    normSq0S g x 2 (hessTensorAt g (fun y => τ * f y - σ * h y + c) x) ≤
      4 * τ ^ 2 * normSq0S g x 2 (metricRicciAt g x + hessTensorAt g f x -
        (1 / (2 * τ)) • metricTensor0S g x) +
      4 * σ ^ 2 * normSq0S g x 2 (metricRicciAt g x + hessTensorAt g h x -
        (1 / (2 * σ)) • metricTensor0S g x) +
      2 * (σ - τ) ^ 2 * normSq0S g x 2 (metricRicciAt g x) := by
  rw [hessTensorAt_potential_difference_eq g hf hh hτ hσ]
  have hadd := normSq0S_add_le g x 2
    (τ • (metricRicciAt g x + hessTensorAt g f x - (1 / (2 * τ)) • metricTensor0S g x) -
      σ • (metricRicciAt g x + hessTensorAt g h x - (1 / (2 * σ)) • metricTensor0S g x))
    ((σ - τ) • metricRicciAt g x)
  have hsub := normSq0S_sub_le g x 2
    (τ • (metricRicciAt g x + hessTensorAt g f x - (1 / (2 * τ)) • metricTensor0S g x))
    (σ • (metricRicciAt g x + hessTensorAt g h x - (1 / (2 * σ)) • metricTensor0S g x))
  simp only [normSq0S_smul] at hadd hsub
  linarith only [hadd, hsub]

end DifferentialGeometry.Geometry.Connection
