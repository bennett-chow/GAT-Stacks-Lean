/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Hamilton.HalfTimeConjugate
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-! # Fisher integrability from the actual pointwise Hamilton entropy bound -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]

/-- A pointwise information-entropy inequality proves integrability before the
integral comparison is made. The entropy may be signed; no Fisher integral is
assumed finite. -/
theorem integrable_information_of_entropy_bound
    (g : SmoothRiemannianMetric I M) (μ : Measure M) {u f : M → ℝ} {s C c : ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hpos : ∀ x, 0 < u x) (hs : 0 < s)
    (hiu : Integrable u μ) (hifu : Integrable (fun x => f x * u x) μ)
    (hbound : ∀ x, s * (g.inner x (gradientFun g u x) (gradientFun g u x) / u x) ≤
      C * (f x * u x + c * u x)) :
    Integrable (fun x => g.inner x (gradientFun g u x) (gradientFun g u x) / u x) μ ∧
      s * (∫ x, g.inner x (gradientFun g u x) (gradientFun g u x) / u x ∂μ) ≤
        C * ((∫ x, f x * u x ∂μ) + c * ∫ x, u x ∂μ) := by
  let E := fun x => g.inner x (gradientFun g u x) (gradientFun g u x) / u x
  have hEn (x : M) : 0 ≤ E x :=
    div_nonneg (metric_inner_self_nonneg g x _) (hpos x).le
  have hEc : Continuous E :=
    (normGradSqFun_continuous g hu).div hu.continuous (fun x => (hpos x).ne')
  have hid := (hifu.add (hiu.const_mul c)).const_mul (C / s)
  have he (x : M) : E x ≤ (C / s) * (f x * u x + c * u x) := by
    have hh := (le_div_iff₀ hs).mpr (by simpa only [mul_comm] using hbound x)
    convert hh using 1; ring
  have hiE : Integrable E μ := hid.mono' hEc.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hEn x)]
      exact he x))
  refine ⟨hiE, ?_⟩
  calc
    _ = ∫ x, s * E x ∂μ := (integral_const_mul s E).symm
    _ ≤ ∫ x, C * (f x * u x + c * u x) ∂μ :=
      integral_mono (hiE.const_mul s) ((hifu.add (hiu.const_mul c)).const_mul C) hbound
    _ = _ := by
      rw [integral_const_mul, integral_add hifu (hiu.const_mul c), integral_const_mul]

end RicciFlow.Analysis.Parabolic
