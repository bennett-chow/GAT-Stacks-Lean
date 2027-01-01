/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Product
import Mathlib.LinearAlgebra.Basis.Prod

/-! # Orthonormality of the direct-sum basis for a product metric -/

set_option autoImplicit false
noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.SmoothRiemannianMetric
variable {E F H K M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N]

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The direct-sum basis of two metric-orthonormal bases is product-orthonormal. -/
theorem prod_basis_orthonormal
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N) (x : M × N)
    (B : Module.Basis ι ℝ (TangentSpace I x.1))
    (C : Module.Basis κ ℝ (TangentSpace J x.2))
    (hB : ∀ i j, g.inner x.1 (B i) (B j) = if i = j then 1 else 0)
    (hC : ∀ i j, h.inner x.2 (C i) (C j) = if i = j then 1 else 0) :
    ∀ i j, (g.prod h).inner x (B.prod C i) (B.prod C j) = if i = j then 1 else 0 := by
  intro i j
  apply (SmoothRiemannianMetric.prod_inner g h x (B.prod C i) (B.prod C j)).trans
  cases i <;> cases j <;> simp [Module.Basis.prod_apply, hB, hC]

end DifferentialGeometry.SmoothRiemannianMetric
