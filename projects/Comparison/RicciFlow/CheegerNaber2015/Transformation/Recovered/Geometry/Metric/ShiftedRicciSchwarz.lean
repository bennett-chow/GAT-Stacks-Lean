/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.LocalBochnerSubsolution
import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-! Mixed Ricci control from a lower bound through the positive shifted Ricci form. -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry
open Geometry.Curvature Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A Ricci lower bound makes the actual shifted Ricci form positive semidefinite,
so its mixed entry satisfies the canonical bilinear Cauchy--Schwarz inequality. -/
theorem shifted_ricci_pairing_sq_le_diagonal_product
    (g : SmoothRiemannianMetric I M) (x : M) {κ : ℝ}
    (hRic : ∀ v : TangentSpace I x, -κ * g.inner x v v ≤ ricciTensor g x v v)
    (v w : TangentSpace I x) :
    (ricciTensor g x v w + κ * g.inner x v w) ^ 2 ≤
      (ricciTensor g x v v + κ * g.inner x v v) *
        (ricciTensor g x w w + κ * g.inner x w w) := by
  let B : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    ContinuousLinearMap.toLinearMap₁₂ (ricciTensor g x) +
    κ • ContinuousLinearMap.toLinearMap₁₂ (g.inner x)
  have hB0 (z : TangentSpace I x) : 0 ≤ B z z := by
    change 0 ≤ ricciTensor g x z z + κ * g.inner x z z
    linarith [hRic z]
  have hBsym : LinearMap.IsSymm B := by
    refine ⟨?_⟩
    intro z t
    change ricciTensor g x z t + κ * g.inner x z t =
      ricciTensor g x t z + κ * g.inner x t z
    rw [ricciTensor_symm g x z t, g.symm x z t]
  exact LinearMap.BilinForm.apply_sq_le_of_symm B hB0 hBsym v w

/-- The mixed Ricci entry is controlled by the positive shifted diagonal entries
and the metric error. This uses only the lower bound, with no upper Ricci bound. -/
theorem abs_ricci_pairing_le_shifted_diagonal_sqrts
    (g : SmoothRiemannianMetric I M) (x : M) {κ : ℝ} (hκ : 0 ≤ κ)
    (hRic : ∀ z : TangentSpace I x, -κ * g.inner x z z ≤ ricciTensor g x z z)
    (v w : TangentSpace I x) :
    |ricciTensor g x v w| ≤
      Real.sqrt (ricciTensor g x v v + κ * g.inner x v v) *
        Real.sqrt (ricciTensor g x w w + κ * g.inner x w w) +
      κ * (Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w)) := by
  have hQ (z : TangentSpace I x) : 0 ≤ ricciTensor g x z z + κ * g.inner x z z := by
    linarith [hRic z]
  have hshift := Real.abs_le_sqrt (shifted_ricci_pairing_sq_le_diagonal_product g x hRic v w)
  rw [Real.sqrt_mul (hQ v)] at hshift
  have hmetric : |g.inner x v w| ≤ Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w) := by
    have hb : LinearMap.IsSymm (ContinuousLinearMap.toLinearMap₁₂ (g.inner x)) :=
      ⟨fun z t => g.symm x z t⟩
    have hs := Real.abs_le_sqrt (LinearMap.BilinForm.apply_sq_le_of_symm
      (ContinuousLinearMap.toLinearMap₁₂ (g.inner x))
      (metric_inner_self_nonneg g x) hb v w)
    change |g.inner x v w| ≤ Real.sqrt (g.inner x v v * g.inner x w w) at hs
    rwa [Real.sqrt_mul (metric_inner_self_nonneg g x v)] at hs
  calc
    |ricciTensor g x v w| =
        |(ricciTensor g x v w + κ * g.inner x v w) - κ * g.inner x v w| := by ring_nf
    _ ≤ |ricciTensor g x v w + κ * g.inner x v w| + |κ * g.inner x v w| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        abs_sub_le (ricciTensor g x v w + κ * g.inner x v w) 0 (κ * g.inner x v w)
    _ ≤ Real.sqrt (ricciTensor g x v v + κ * g.inner x v v) *
          Real.sqrt (ricciTensor g x w w + κ * g.inner x w w) +
          κ * (Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w)) := by
      rw [abs_mul, abs_of_nonneg hκ]
      exact add_le_add hshift (mul_le_mul_of_nonneg_left hmetric hκ)
end DifferentialGeometry
