/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! # The square-root heat operator on the positive locus

The intrinsic chain rule needs only two spatial derivatives and the actual
time derivative. Positivity is explicit; no smoothness at zero is inferred.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter Manifold
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem sqrt_second_deriv {z : ℝ} (hz : 0 < z) :
    HasDerivAt (deriv Real.sqrt) (-1 / (4 * Real.sqrt z ^ 3)) z := by
  have he : deriv Real.sqrt =ᶠ[𝓝 z] (fun y => 1 / (2 * Real.sqrt y)) := by
    filter_upwards [eventually_ne_nhds hz.ne'] with y hy
    exact (Real.hasDerivAt_sqrt hy).deriv
  have hn : 2 * Real.sqrt z ≠ 0 := mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr hz).ne'
  have h := ((Real.hasDerivAt_sqrt hz.ne').const_mul 2).inv hn
  have hd : HasDerivAt (fun y => 1 / (2 * Real.sqrt y))
      (-1 / (4 * Real.sqrt z ^ 3)) z := by
    convert h using 1
    · simp only [Pi.inv_def, one_div]
    · field_simp
      ring
  exact hd.congr_of_eventuallyEq he

/-- The actual square-root heat operator on the positive locus. -/
theorem heat_sqrt_operator (g : SmoothRiemannianMetric I M)
    {F : ℝ → M → ℝ} {t : ℝ} (hF : ContMDiff I 𝓘(ℝ) 2 (F t)) {x : M}
    (hx : 0 < F t x) (ht : DifferentiableAt ℝ (fun q => F q x) t) :
    deriv (fun q => Real.sqrt (F q x)) t -
      laplacian (LeviCivita g) g (fun y => Real.sqrt (F t y)) x =
      (deriv (fun q => F q x) t - laplacian (LeviCivita g) g (F t) x) /
        (2 * Real.sqrt (F t x)) +
      g.inner x (gradientFun g (F t) x) (gradientFun g (F t) x) /
        (4 * Real.sqrt (F t x) ^ 3) := by
  have hphi : ∀ᶠ z in 𝓝 (F t x), DifferentiableAt ℝ Real.sqrt z := by
    filter_upwards [eventually_ne_nhds hx.ne'] with z hz
    exact (Real.hasDerivAt_sqrt hz).differentiableAt
  have hlap := laplacian_comp_of_eventually_differentiable (LeviCivita g) g hphi
    (sqrt_second_deriv hx).differentiableAt
    (Eventually.of_forall (hF.mdifferentiable (by norm_num)))
    ((gradientFun_contMDiffAt_one g hF.contMDiffAt).mdifferentiableAt one_ne_zero)
  rw [(Real.hasDerivAt_sqrt hx.ne').deriv, (sqrt_second_deriv hx).deriv] at hlap
  rw [(ht.hasDerivAt.sqrt hx.ne').deriv,hlap]
  ring
/-- A denominator-free criterion for a positive square root to be a heat subsolution. -/
theorem heat_sqrt_nonpos_iff (g : SmoothRiemannianMetric I M)
    {F : ℝ → M → ℝ} {t : ℝ} (hF : ContMDiff I 𝓘(ℝ) 2 (F t)) {x : M}
    (hx : 0 < F t x) (ht : DifferentiableAt ℝ (fun q => F q x) t) :
    deriv (fun q => Real.sqrt (F q x)) t -
      laplacian (LeviCivita g) g (fun y => Real.sqrt (F t y)) x ≤ 0 ↔
      2 * F t x * (deriv (fun q => F q x) t -
        laplacian (LeviCivita g) g (F t) x) +
        g.inner x (gradientFun g (F t) x) (gradientFun g (F t) x) ≤ 0 := by
  rw [heat_sqrt_operator g hF hx ht]
  set Q := Real.sqrt (F t x)
  have hQ : 0 < Q := Real.sqrt_pos.mpr hx
  have hsq : F t x = Q ^ 2 := (Real.sq_sqrt hx.le).symm
  have he (A G : ℝ) : A / (2 * Q) + G / (4 * Q ^ 3) =
      (2 * F t x * A + G) / (4 * Q ^ 3) := by
    rw [hsq]
    field_simp
    ring
  rw [he]
  rw [div_le_iff₀ (mul_pos (by norm_num) (pow_pos hQ 3)), zero_mul]
end DifferentialGeometry.Geometry.Operator
