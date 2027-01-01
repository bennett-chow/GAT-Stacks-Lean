/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Matrix.Determinant
import RicciFlow.Geometry.Flow.RicciFlow.NativeParallelAffine

/-! # Product rule for the negative real Hessian trace -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Product rule with the frame frozen only at the evaluation point. -/
def nativeTraceProductContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (e : Module.Basis (Fin m) ℝ E) (z : E) (f g : E → ℝ),
    ContDiffAt ℝ ∞ f z → ContDiffAt ℝ ∞ g z →
    nativeMetricTrace e z (f * g) = f z * nativeMetricTrace e z g +
      g z * nativeMetricTrace e z f -
        2 * ∑ i, fderiv ℝ f z (e i) * fderiv ℝ g z (e i)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem product_diagonal (z v : E) (f g : E → ℝ) (hf : ContDiffAt ℝ ∞ f z)
    (hg : ContDiffAt ℝ ∞ g z) :
    fderiv ℝ (fderiv ℝ (f * g)) z v v =
      f z * fderiv ℝ (fderiv ℝ g) z v v + g z * fderiv ℝ (fderiv ℝ f) z v v +
      2 * (fderiv ℝ f z v * fderiv ℝ g z v) := by
  have eq : (fun p => fderiv ℝ (f * g) p v) =ᶠ[𝓝 z]
      fun p => f p * fderiv ℝ g p v + g p * fderiv ℝ f p v := by
    filter_upwards [(hf.of_le (m := 1) (by simp)).eventually (by simp),
      (hg.of_le (m := 1) (by simp)).eventually (by simp)] with p hp hq
    rw [fderiv_mul hp.differentiableAt_one hq.differentiableAt_one]
    simp
  have dp : DifferentiableAt ℝ (fderiv ℝ (f * g)) z :=
    ((hf.mul hg).fderiv_right (m := 1) (by simp)).differentiableAt_one
  have df := (hf.differentiableAt (by simp)).hasFDerivAt
  have dg := (hg.differentiableAt (by simp)).hasFDerivAt
  have dv := hasFDerivAt_const (𝕜 := ℝ) v z
  have df₂ := (hf.fderiv_right (m := 1) (by simp)).differentiableAt_one.hasFDerivAt
  have dg₂ := (hg.fderiv_right (m := 1) (by simp)).differentiableAt_one.hasFDerivAt
  have hd := ((df.mul (dg₂.clm_apply dv)).fun_add (dg.mul (df₂.clm_apply dv))).fderiv
  have hv := congrArg (fun L => L v) (eq.fderiv_eq.trans hd)
  rw [fderiv_clm_apply dp (differentiableAt_const v)] at hv
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, fderiv_fun_const, Pi.zero_apply, zero_apply,
    map_zero, zero_add] at hv
  linarith only [hv]

/-- Sum the ordinary product identity in the same frozen basis.
The mixed first derivatives enter with a minus sign. -/
theorem native_trace_product : nativeTraceProductContract := by
  intro E _ _ m e z f g hf hg
  unfold nativeMetricTrace
  simp only [product_diagonal z _ f g hf hg, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end DifferentialGeometry.PDE.RicciFlow
end
