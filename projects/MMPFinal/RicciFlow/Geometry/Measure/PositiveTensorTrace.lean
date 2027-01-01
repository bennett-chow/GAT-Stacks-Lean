/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.MetricFiberData.PositiveTrace
import DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integrability from a positive terminal trace

A bounded weighted directional contraction is controlled by the actual
metric-raised trace. All objects remain tied to their pointwise tensor
and metric; finite total volume is not assumed.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M]
/-- An integrable positive metric trace controls every bounded weighted directional contraction. -/
theorem integrable_weighted_positive_bilinear_of_trace
    (g : SmoothRiemannianMetric I M) (μ : Measure M)
    (S : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (hS : ∀ x, (S x).IsPosSemidef)
    (B : (x : M) → TangentSpace I x) (w : M → ℝ)
    (hSB : AEStronglyMeasurable (fun x => S x (B x) (B x)) μ)
    (hwmeas : AEStronglyMeasurable w μ)
    {W A : ℝ} (hw : ∀ x, |w x| ≤ W)
    (hB : ∀ x, g.inner x (B x) (B x) ≤ A ^ 2) :
    let tr : M → ℝ := fun x => LinearMap.trace ℝ (TangentSpace I x)
      ((tangentMetricData g x).metric.sharp.toLinearMap.comp (S x))
    Integrable tr μ →
    Integrable (fun x => w x * S x (B x) (B x)) μ ∧
      (∫ x, |w x * S x (B x) (B x)| ∂μ) ≤ W * A ^ 2 * (∫ x, tr x ∂μ) := by
  dsimp only
  intro htr
  let tr : M → ℝ := fun x => LinearMap.trace ℝ (TangentSpace I x)
    ((tangentMetricData g x).metric.sharp.toLinearMap.comp (S x))
  have hb (x : M) : |w x * S x (B x) (B x)| ≤ (W * A ^ 2) * tr x := by
    have hp := (tangentMetricData g x).metric.trace_sharp_comp_nonneg_and_apply_self_le
      (S x) (hS x)
    have ht0 : 0 ≤ tr x := hp.1
    have hs : S x (B x) (B x) ≤ tr x * g.inner x (B x) (B x) := hp.2 (B x)
    have hsA : S x (B x) (B x) ≤ A ^ 2 * tr x := by
      calc
        _ ≤ tr x * g.inner x (B x) (B x) := hs
        _ ≤ tr x * A ^ 2 := mul_le_mul_of_nonneg_left (hB x) ht0
        _ = _ := mul_comm _ _
    have hW : 0 ≤ W := (abs_nonneg (w x)).trans (hw x)
    rw [abs_mul, abs_of_nonneg ((hS x).nonneg (B x))]
    calc
      _ ≤ W * (A ^ 2 * tr x) := mul_le_mul (hw x) hsA ((hS x).nonneg (B x)) hW
      _ = _ := by ring
  have hd := htr.const_mul (W * A ^ 2)
  have hi : Integrable (fun x => w x * S x (B x) (B x)) μ :=
    hd.mono' (hwmeas.mul hSB) (Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using hb x)
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ x, (W * A ^ 2) * tr x ∂μ := integral_mono hi.abs hd hb
    _ = _ := integral_const_mul _ _
end DifferentialGeometry.Integral.Measure

