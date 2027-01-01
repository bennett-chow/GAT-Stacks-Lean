/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Moser.ReferenceMovingMoment

/-! # Local cylinder mass transfer without boundary integrability assumptions -/
noncomputable section
open Bundle Set Filter Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual compact reference-cylinder mass is bounded by the extended
nonnegative moving-volume integral on the original local domain. The outer
integral may be infinite; no smoothness or boundedness at its boundary is assumed. -/
theorem reference_cylinder_mass_le_moving_lintegral
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b C : ℝ} (hab : a ≤ b) (hC : 0 < C)
    {K V : Set M} (hK : IsCompact K) (hKV : K ⊆ V)
    {u : ℝ → M → ℝ} (hu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ K))
    (hu0 : ∀ t ∈ Icc a b, ∀ x ∈ V, 0 ≤ u t x)
    (hmetric : ∀ t ∈ Icc a b, ∀ x ∈ K, ∀ v : TangentSpace I x,
      q.inner x v v ≤ C * (g t).inner x v v) :
    ENNReal.ofReal (∫ z in Icc a b ×ˢ K, u z.1 z.2
      ∂volume.prod (riemannianVolumeMeasure I M q)) ≤
      ENNReal.ofReal (Real.sqrt (C ^ Module.finrank ℝ E)) *
        ∫⁻ t in Icc a b, ∫⁻ x in V, ENNReal.ofReal (u t x)
          ∂riemannianVolumeMeasure I M (g t) := by
  have hq : LocallySmoothOn (fun _ : ℝ => q) (Icc a b) := by
    intro z _
    exact ⟨univ, Filter.univ_mem, fun p => q.inner p.2,
      (q.contMDiff.comp contMDiff_snd).contMDiffOn, fun _ _ _ => rfl⟩
  have hcq := Integration.Measure.continuousOn_setIntegral_moving_volume_compact
    hq isCompact_Icc q hK hu
  have he := (compact_cylinder_power_integral q hab (by norm_num : (0 : ℝ) ≤ 1) hK hu).2
  simp only [Real.rpow_one] at he
  rw [he, intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  rw [ofReal_integral_eq_lintegral_ofReal hcq.integrableOn_Icc]
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' measurableSet_Icc
    intro t ht
    have hus : ContinuousOn (u t) K := hu.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨ht, hx⟩)
    have hc := Integration.Measure.setIntegral_le_of_local_metric_comparison
      (g t) q hK hC (hmetric t ht) hus (fun x hx => hu0 t ht x (hKV hx))
    let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g t)
    have hi := hus.integrableOn_compact hK (μ := riemannianVolumeMeasure I M (g t))
    have heq := ofReal_integral_eq_lintegral_ofReal hi
      (by filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
          exact hu0 t ht x (hKV hx))
    calc
      _ ≤ ENNReal.ofReal (Real.sqrt (C ^ Module.finrank ℝ E) *
          ∫ x in K, u t x ∂riemannianVolumeMeasure I M (g t)) := ENNReal.ofReal_le_ofReal hc
      _ = _ := by rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), heq]
      _ ≤ _ := mul_le_mul_right (lintegral_mono_set hKV) _
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact setIntegral_nonneg hK.measurableSet (fun x hx => hu0 t ht x (hKV hx))

end RicciFlow.Analysis.Parabolic
