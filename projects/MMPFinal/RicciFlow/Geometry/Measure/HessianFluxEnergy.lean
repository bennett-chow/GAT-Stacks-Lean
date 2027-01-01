/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.HessianFlux
import DifferentialGeometry.Geometry.Metric.Evaluation

/-!
# Finite energy of the actual paired Hessian flux

Bounded coefficients and directions, together with finite scalar gradient
energy, produce integrability and an integral bound for the constructed
paired flux. The measure may have infinite total volume.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

open DifferentialGeometry.Geometry.Metric
variable [MeasurableSpace M] [BorelSpace M]
omit [I.Boundaryless] [T2Space M] in
/-- Bounded directions and coefficient produce finite energy of the actual paired Hessian flux. -/
theorem integrable_pairedHessianFlux_energy
    (g : SmoothRiemannianMetric I M) (w φ : C^∞⟮I, M; ℝ⟯)
    (B K : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (μ : Measure M)
    {W C : ℝ} (hw : ∀ x, |w x| ≤ W)
    (hB : ∀ x, g.inner x (B x) (B x) ≤ C ^ 2)
    (hK : ∀ x, g.inner x (K x) (K x) ≤ C ^ 2)
    (hφ : Integrable (fun x => g.inner x (gradientFun g φ x) (gradientFun g φ x)) μ) :
    let F := (1 / 2 : ℝ) • (rankOneHessianFlux w φ B + rankOneHessianFlux w φ K)
    Integrable (fun x => g.inner x (F x) (F x)) μ ∧
      (∫ x, g.inner x (F x) (F x) ∂μ) ≤
        W ^ 2 * C ^ 4 * (∫ x, g.inner x (gradientFun g φ x) (gradientFun g φ x) ∂μ) := by
  let F := (1 / 2 : ℝ) • (rankOneHessianFlux w φ B + rankOneHessianFlux w φ K)
  change Integrable (fun x => g.inner x (F x) (F x)) μ ∧ _
  have hb (x : M) : g.inner x (F x) (F x) ≤
      W ^ 2 * C ^ 4 * g.inner x (gradientFun g φ x) (gradientFun g φ x) := by
    let b := rankOneHessianFlux w φ B x
    let k := rankOneHessianFlux w φ K x
    have h₁ := metric_energy_rankOneHessianFlux_le g φ x (B x) (hw x) (hB x)
    have h₂ := metric_energy_rankOneHessianFlux_le g φ x (K x) (hw x) (hK x)
    change g.inner x b b ≤ _ at h₁
    change g.inner x k k ≤ _ at h₂
    have hp := metric_inner_self_nonneg g x (b - k)
    have hid : g.inner x (b + k) (b + k) + g.inner x (b - k) (b - k) =
        2 * (g.inner x b b + g.inner x k k) := by
      simp only [map_add, add_apply, map_sub, sub_apply]
      ring
    change g.inner x ((1 / 2 : ℝ) • (b + k)) ((1 / 2 : ℝ) • (b + k)) ≤ _
    rw [g.metric_inner_smul_self]
    nlinarith
  have hd := hφ.const_mul (W ^ 2 * C ^ 4)
  have hi : Integrable (fun x => g.inner x (F x) (F x)) μ := by
    apply hd.mono' (contMDiff_metric_inner g F F).continuous.measurable.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (metric_inner_self_nonneg g x (F x))]
        using hb x
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ x, W ^ 2 * C ^ 4 *
        g.inner x (gradientFun g φ x) (gradientFun g φ x) ∂μ :=
      integral_mono hi hd hb
    _ = _ := integral_const_mul _ _
end DifferentialGeometry.Geometry.Operator

