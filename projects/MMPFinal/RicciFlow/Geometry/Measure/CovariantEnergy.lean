/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.MetricFiberData.HomEvaluation
import DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData
import DifferentialGeometry.Geometry.Metric.Evaluation
import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Covariant energy along bounded directions

The actual full metric Hom energy of the Levi-Civita derivative controls
its evaluation along a bounded smooth direction. Both measurability and
integrability of that derivative are proved, without finite volume.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]
/-- Finite full covariant energy controls the actual derivative along a bounded smooth field. -/
theorem integrable_covariantDerivativeAlong_energy
    (g : SmoothRiemannianMetric I M) (μ : Measure M)
    (B U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {A : ℝ} (hU : ∀ x, g.inner x (U x) (U x) ≤ A ^ 2) :
    let e : M → ℝ := fun x =>
      (MetricFiberData.hom (tangentMetricData g x).metric (tangentMetricData g x).metric).inner
        ((LeviCivita g).toFun B x).toLinearMap ((LeviCivita g).toFun B x).toLinearMap
    Integrable e μ →
    Integrable (fun x => g.inner x ((LeviCivita g).toFun B x (U x))
      ((LeviCivita g).toFun B x (U x))) μ ∧
    (∫ x, g.inner x ((LeviCivita g).toFun B x (U x))
      ((LeviCivita g).toFun B x (U x)) ∂μ) ≤ A ^ 2 * (∫ x, e x ∂μ) := by
  dsimp only
  intro he
  let e : M → ℝ := fun x =>
    (MetricFiberData.hom (tangentMetricData g x).metric (tangentMetricData g x).metric).inner
      ((LeviCivita g).toFun B x).toLinearMap ((LeviCivita g).toFun B x).toLinearMap
  have hconn : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E) x ((LeviCivita g).toFun B x)) := by
    rw [← contMDiffOn_univ]
    apply LeviCivita_section_contMDiffOn_univ g
    simpa only [ENat.coe_top_add_one] using B.contMDiff.contMDiffOn
  let V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun x => (LeviCivita g).toFun B x (U x), hconn.clm_bundle_apply U.contMDiff⟩
  have hb (x : M) : g.inner x (V x) (V x) ≤ A ^ 2 * e x := by
    let D := (tangentMetricData g x).metric
    have hp := D.inner_apply_self_le_hom_inner_mul D
      ((LeviCivita g).toFun B x).toLinearMap (U x)
    have he0 : 0 ≤ e x := (MetricFiberData.hom D D).inner_nonneg _
    change g.inner x (V x) (V x) ≤ e x * g.inner x (U x) (U x) at hp
    calc
      _ ≤ e x * g.inner x (U x) (U x) := hp
      _ ≤ e x * A ^ 2 := mul_le_mul_of_nonneg_left (hU x) he0
      _ = _ := mul_comm _ _
  have hdom := he.const_mul (A ^ 2)
  have hi : Integrable (fun x => g.inner x (V x) (V x)) μ := by
    apply hdom.mono' (contMDiff_metric_inner g V V).continuous.measurable.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (metric_inner_self_nonneg g x (V x))]
        using hb x
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ x, A ^ 2 * e x ∂μ := integral_mono hi hdom hb
    _ = _ := integral_const_mul _ _
end DifferentialGeometry.Geometry.Operator

