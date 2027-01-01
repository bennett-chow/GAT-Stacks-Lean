/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Scalar composition of the heat residual on its actual time domain -/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Parabolic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The exact scalar chain rule for the heat residual, with time
derivatives within the supplied domain. Only spatial C2 regularity at
the given time is required; the metric need not belong to a flow. -/
theorem heat_residualWithin_comp
    (g : SmoothRiemannianMetric I M) (u : ℝ → M → ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) {J : Set ℝ} {t : ℝ} (x : M)
    (hJ : UniqueDiffWithinAt ℝ J t) (hu : ContMDiff I 𝓘(ℝ) 2 (u t))
    (ht : DifferentiableWithinAt ℝ (fun r => u r x) J t) :
    derivWithin (fun r => φ (u r x)) J t -
        laplacian (LeviCivita g) g (fun y => φ (u t y)) x =
      deriv φ (u t x) * (derivWithin (fun r => u r x) J t -
        laplacian (LeviCivita g) g (u t) x) -
          deriv (deriv φ) (u t x) * normGradSqFun g (u t) x := by
  have hd := (((hφ.differentiable (by norm_num) (u t x)).hasDerivAt).comp_hasDerivWithinAt
    t ht.hasDerivWithinAt).derivWithin hJ
  have hgrad := (gradientFun_contMDiffAt_one g (x₀ := x)
    hu.contMDiffAt).mdifferentiableAt (by norm_num)
  have hlap := laplacian_comp (LeviCivita g) g (hφ.differentiable (by norm_num))
    (hφ.differentiable_deriv_two (u t x))
    (fun y => hu.mdifferentiableAt (by norm_num) (x := y)) hgrad
  rw [show derivWithin (fun r => φ (u r x)) J t =
    deriv φ (u t x) * derivWithin (fun r => u r x) J t from hd, hlap]
  change _ = _ - deriv (deriv φ) (u t x) *
    g.inner x (gradientFun g (u t) x) (gradientFun g (u t) x)
  ring

/-- The ordinary-derivative chain rule follows by taking the whole real
line as the time domain. -/
theorem heat_residual_comp
    (g : SmoothRiemannianMetric I M) (u : ℝ → M → ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) {t : ℝ} (x : M)
    (hu : ContMDiff I 𝓘(ℝ) 2 (u t)) (ht : DifferentiableAt ℝ (fun r => u r x) t) :
    deriv (fun r => φ (u r x)) t -
        laplacian (LeviCivita g) g (fun y => φ (u t y)) x =
      deriv φ (u t x) * (deriv (fun r => u r x) t -
        laplacian (LeviCivita g) g (u t) x) -
          deriv (deriv φ) (u t x) * normGradSqFun g (u t) x := by
  simpa only [derivWithin_univ] using heat_residualWithin_comp g u hφ x
    uniqueDiffWithinAt_univ hu ht.differentiableWithinAt

end RicciFlow.Analysis.Parabolic
