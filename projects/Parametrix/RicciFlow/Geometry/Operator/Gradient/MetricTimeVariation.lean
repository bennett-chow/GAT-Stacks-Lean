/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquaredTime
import DifferentialGeometry.Geometry.Metric.Family.TimeDerivative

/-! # Actual squared-gradient variation for an arbitrary smooth moving metric -/

set_option autoImplicit false
noncomputable section
open Bundle Set Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The gradient-energy derivative contains the negative actual metric
derivative, for arbitrary metric evolution and signed scalar functions. -/
theorem hasDerivAt_gradient_energy_of_metric_variation
    (g : ℝ → SmoothRiemannianMetric I M) (u : ℝ → M → ℝ) (ut : M → ℝ)
    {t : ℝ} {x : M} (A : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hg : ∀ v w : TangentSpace I x,
      HasDerivAt (fun r => (g r).inner x v w) (A v w) t)
    (hdu : ∀ v : TangentSpace I x,
      HasDerivAt (fun r => mvfderiv I (u r) x v) (mvfderiv I ut x v) t) :
    HasDerivAt (fun r => (g r).inner x (gradientFun (g r) (u r) x)
      (gradientFun (g r) (u r) x))
      (-A (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x) +
        2 * (g t).inner x (gradientFun (g t) ut x) (gradientFun (g t) (u t) x)) t := by
  let Q : Tensor0SSpace 2 I x := (- (1 / 2 : ℝ)) •
    (((continuousMultilinearCurryFin1 ℝ E ℝ).symm.toContinuousLinearMap).comp A).uncurryLeft
  have hQ (v w : TangentSpace I x) :
      Q (fun a : Fin 2 => if a = 0 then v else w) = -(1 / 2 : ℝ) * A v w := by
    rfl
  have hmetric (v w : TangentSpace I x) :
      HasDerivAt (fun r => (g r).inner x v w)
        (-2 * Q (fun a : Fin 2 => if a = 0 then v else w)) t := by
    rw [hQ]
    convert hg v w using 1; ring
  have hh := normGradSq_time g u ut Q hmetric hdu
  rw [hQ] at hh
  convert hh using 1; ring

end RicciFlow.Geometry.Operator
