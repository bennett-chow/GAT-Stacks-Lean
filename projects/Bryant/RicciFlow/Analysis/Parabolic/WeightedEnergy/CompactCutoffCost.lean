/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CompactEnergy

/-! # Actual local cutoff costs from a support-local gradient bound -/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry Filter
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A compact Lipschitz cutoff bounded by one has mass and gradient costs
controlled by the actual square mass on any enclosing compact set. Both
integrability assertions are conclusions; no global solution bound is needed. -/
theorem compact_cutoff_cost_le
    (g : SmoothRiemannianMetric I M) {w u : M → ℝ} {K : Set M} {B : ℝ}
    (hK : IsCompact K) (hB : 0 ≤ B)
    (hw : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (w ∘ (extChartAt I α).symm))
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) (hwK : tsupport w ⊆ K)
    (hu : Continuous u)
    (hgrad : ∀ x ∈ tsupport w, g.inner x (gradientFun g w x) (gradientFun g w x) ≤ B) :
    Integrable (fun x => w x ^ 2 * u x ^ 2) (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => u x ^ 2 * g.inner x (gradientFun g w x) (gradientFun g w x))
      (riemannianVolumeMeasure I M g) ∧
    (∫ x, w x ^ 2 * u x ^ 2 ∂riemannianVolumeMeasure I M g) ≤
      (∫ x in K, u x ^ 2 ∂riemannianVolumeMeasure I M g) ∧
    (∫ x, u x ^ 2 * g.inner x (gradientFun g w x) (gradientFun g w x)
      ∂riemannianVolumeMeasure I M g) ≤
      B * (∫ x in K, u x ^ 2 ∂riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hKi : Integrable (K.indicator (fun x => u x ^ 2)) μ :=
    (integrable_indicator_iff hK.measurableSet).2
      ((hu.pow 2).continuousOn.integrableOn_compact hK)
  have hmass (x : M) : w x ^ 2 * u x ^ 2 ≤ K.indicator (fun y => u y ^ 2) x := by
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      have hw2 : w x ^ 2 ≤ 1 := by nlinarith only [hw0 x, hw1 x]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hw2 (sq_nonneg (u x))
    · rw [indicator_of_notMem hx,
        image_eq_zero_of_notMem_tsupport (fun hwx => hx (hwK hwx))]
      simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, le_refl]
  have herr (x : M) : u x ^ 2 * g.inner x (gradientFun g w x) (gradientFun g w x) ≤
      B * K.indicator (fun y => u y ^ 2) x := by
    by_cases hx : x ∈ tsupport w
    · rw [indicator_of_mem (hwK hx)]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hgrad x hx) (sq_nonneg (u x))
    · rw [RicciFlow.Geometry.Operator.gradientFun_eq_zero_of_notMem_tsupport g hx, map_zero]
      simp only [mul_zero]
      exact mul_nonneg hB (indicator_nonneg (fun _ _ => sq_nonneg _) x)
  have hmi : Integrable (fun x => w x ^ 2 * u x ^ 2) μ :=
    hKi.mono' (((Sobolev.continuous_of_chart_locallyLipschitz hw).pow 2).mul
      (hu.pow 2)).aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        exact hmass x)
  have hei : Integrable (fun x => u x ^ 2 * g.inner x
      (gradientFun g w x) (gradientFun g w x)) μ :=
    (hKi.const_mul B).mono' ((hu.pow 2).aestronglyMeasurable.mul
      (measurable_inner_gradientFun g w w).aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (metric_inner_self_nonneg g x _))]
        exact herr x)
  refine ⟨hmi, hei, ?_, ?_⟩
  · simpa only [integral_indicator hK.measurableSet] using integral_mono hmi hKi hmass
  · simpa only [integral_const_mul, integral_indicator hK.measurableSet] using
      integral_mono hei (hKi.const_mul B) herr

end RicciFlow.Analysis.Parabolic
