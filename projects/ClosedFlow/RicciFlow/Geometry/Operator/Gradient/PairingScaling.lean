/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Scaling

/-! # Scaling the pairing of two actual gradients -/

set_option autoImplicit false
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A constant positive metric scaling multiplies a gradient pairing by
the inverse scaling factor. No differentiability hypothesis is required
for this algebraic identity of the canonical gradient expressions. -/
theorem gradient_pairing_scaleMetric (c : ℝ) (hc : 0 < c)
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (f h : M → ℝ) (x : M) :
    (DifferentialGeometry.scaleMetric c hc g).inner x
      (gradientFun (DifferentialGeometry.scaleMetric c hc g) f x)
      (gradientFun (DifferentialGeometry.scaleMetric c hc g) h x) =
      c⁻¹ * (g.inner x (gradientFun g f x) (gradientFun g h x)) := by
  rw [gradientFun_scale, gradientFun_scale, DifferentialGeometry.scaleMetric_inner]
  simp only [map_smul, smul_apply, smul_eq_mul]
  field_simp [hc.ne']

end DifferentialGeometry.Geometry.Operator
