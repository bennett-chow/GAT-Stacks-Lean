/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.GradientLipschitz
import DifferentialGeometry.Geometry.Metric.SmoothLipschitz
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-!
# Oscillation from a gradient bound on an actual Riemannian ball

Short paths from the center stay inside the same open ball. Applying the
local differential estimate to both endpoints therefore bounds their
oscillation without a convexity or completeness hypothesis. The gradient
bound is local, and its coefficient may be zero.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.Geometry
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A local gradient-square bound controls pairwise oscillation on the
actual open Riemannian ball. No positive coefficient, global connectedness,
compactness, completeness, or ball convexity is required. -/
theorem abs_sub_le_two_mul_of_gradient_sq_le_on_ball
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {o x y : M} {R : ℝ} {C : ℝ≥0}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f (riemannianBallOf g o R))
    (hgrad : ∀ z ∈ riemannianBallOf g o R,
      g.inner z (gradientFun g f z) (gradientFun g f z) ≤ (C : ℝ) ^ 2)
    (hx : x ∈ riemannianBallOf g o R) (hy : y ∈ riemannianBallOf g o R) :
    |f x - f y| ≤ 2 * (C : ℝ) * R := by
  have hcenter (z : M) (hz : z ∈ riemannianBallOf g o R) :
      |f z - f o| ≤ (C : ℝ) * R := by
    have hz' : riemannianEDistOf g o z < ENNReal.ofReal R := hz
    have hfinite : riemannianEDistOf g o z ≠ ⊤ := (hz'.trans_le le_top).ne
    have hdist : (riemannianEDistOf g o z).toReal < R :=
      ENNReal.toReal_lt_of_lt_ofReal hz'
    have hle : riemannianEDistOf g o z ≤
        ENNReal.ofReal (riemannianEDistOf g o z).toReal := by
      rw [ENNReal.ofReal_toReal hfinite]
    have h := norm_sub_le_mul_of_mfderiv_bound_on_ball g o hf C.coe_nonneg
      (fun q hq v => norm_mfderiv_le_of_gradient_sq_le g f q (C := C) (hgrad q hq) v)
      ENNReal.toReal_nonneg hdist hle
    have h' : |f z - f o| ≤ (C : ℝ) * (riemannianEDistOf g o z).toReal := by
      simpa only [Real.norm_eq_abs] using h
    exact h'.trans (mul_le_mul_of_nonneg_left hdist.le C.coe_nonneg)
  calc
    |f x - f y| ≤ |f x - f o| + |f o - f y| := abs_sub_le _ _ _
    _ = |f x - f o| + |f y - f o| := by rw [abs_sub_comm (f o) (f y)]
    _ ≤ (C : ℝ) * R + (C : ℝ) * R := add_le_add (hcenter x hx) (hcenter y hy)
    _ = 2 * (C : ℝ) * R := by ring

end DifferentialGeometry.Geometry
