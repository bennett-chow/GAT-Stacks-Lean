/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.MovingCompactSetIntegral
import RicciFlow.Analysis.Integration.Measure.CompactSetComparison

/-! # Bounded square mass on an actual moving cylinder -/
noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Integration.Measure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A local amplitude bound and local upper metric comparison give an
explicit square-mass bound on a compact cylinder. No bound on metric derivatives
or total manifold volume is used. -/
theorem bounded_moving_cylinder_square_integral_le
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b L A : ℝ} (hab : a ≤ b) (hg : LocallySmoothOn g (Icc a b)) (hL : 0 < L)
    {K : Set M} (hK : IsCompact K) (u : ℝ → M → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ K))
    (hA : ∀ t ∈ Icc a b, ∀ x ∈ K, |u t x| ≤ A)
    (hupper : ∀ t ∈ Icc a b, ∀ x ∈ K, ∀ v : TangentSpace I x,
      (g t).inner x v v ≤ L * q.inner x v v) :
    (∫ t in a..b, ∫ x in K, u t x ^ 2 ∂riemannianVolumeMeasure I M (g t)) ≤
      (b - a) * Real.sqrt (L ^ Module.finrank ℝ E) * A ^ 2 *
        (riemannianVolumeMeasure I M q).real K := by
  let μ := riemannianVolumeMeasure I M q
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  let : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_ne_top
  have huc (t : ℝ) (ht : t ∈ Icc a b) : ContinuousOn (u t) K :=
    hu.comp (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨ht, hx⟩)
  have hinner (t : ℝ) (ht : t ∈ Icc a b) :
      (∫ x in K, u t x ^ 2 ∂riemannianVolumeMeasure I M (g t)) ≤
      Real.sqrt (L ^ Module.finrank ℝ E) * A ^ 2 * μ.real K := by
    have hcmp := setIntegral_le_of_local_metric_comparison q (g t) hK hL
      (hupper t ht) ((huc t ht).pow 2) (fun _ _ => sq_nonneg _)
    have hi := ((huc t ht).pow 2).integrableOn_compact hK (μ := μ)
    have hbd : (∫ x in K, u t x ^ 2 ∂μ) ≤ A ^ 2 * μ.real K := by
      calc
        _ ≤ ∫ _ in K, A ^ 2 ∂μ := by
          apply setIntegral_mono_on hi (integrable_const _) hK.measurableSet
          intro x hx
          have he := (sq_le_sq₀ (abs_nonneg (u t x))
            ((abs_nonneg _).trans (hA t ht x hx))).mpr (hA t ht x hx)
          simpa only [sq_abs, Pi.pow_apply] using he
        _ = _ := by
          rw [integral_const]
          simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_comm]
    exact hcmp.trans (by simpa only [mul_assoc, Pi.pow_apply] using
      mul_le_mul_of_nonneg_left hbd (Real.sqrt_nonneg _))
  have hc := continuousOn_setIntegral_moving_volume_compact hg isCompact_Icc q hK
    (F := fun t x => u t x ^ 2) ((hu.pow 2).congr (fun _ _ => rfl))
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) hab).2 hc.integrableOn_Icc
  calc
    _ ≤ ∫ _ in a..b, Real.sqrt (L ^ Module.finrank ℝ E) * A ^ 2 * μ.real K :=
      intervalIntegral.integral_mono_on hab hi intervalIntegrable_const hinner
    _ = _ := by rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring

end RicciFlow.Analysis.Integration.Measure
