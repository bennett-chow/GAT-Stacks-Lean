/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.MovingRelativelyCompactSetIntegral
import RicciFlow.Analysis.Integration.Measure.CompactSetComparison
import RicciFlow.Analysis.Parabolic.Moser.CompactCylinderMoments

/-! # Actual local L1 transfer to the evolving volume measure -/
noncomputable section
open Bundle Set Filter Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual reference-cylinder L1 mass is controlled by the evolving-volume
L1 mass on any enclosing measurable relatively compact spatial set. In
particular the enclosing set may be the original open ball. Both iterated
integrals are justified on the original closed time interval. -/
theorem reference_cylinder_mass_le_moving
    (q : SmoothRiemannianMetric I M) {g : ℝ → SmoothRiemannianMetric I M}
    {a b C : ℝ} (hab : a ≤ b) (hg : LocallySmoothOn g (Icc a b)) (hC : 0 < C)
    {K V W : Set M} (hK : IsCompact K) (hV : MeasurableSet V) (hW : IsCompact W)
    (hKV : K ⊆ V) (hVW : V ⊆ W)
    {u : ℝ → M → ℝ} (hu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ W))
    (hu0 : ∀ t ∈ Icc a b, ∀ x ∈ W, 0 ≤ u t x)
    (hmetric : ∀ t ∈ Icc a b, ∀ x ∈ K, ∀ v : TangentSpace I x,
      q.inner x v v ≤ C * (g t).inner x v v) :
    (∫ z in Icc a b ×ˢ K, u z.1 z.2 ∂volume.prod (riemannianVolumeMeasure I M q)) ≤
      Real.sqrt (C ^ Module.finrank ℝ E) *
        (∫ t in a..b, ∫ x in V, u t x ∂riemannianVolumeMeasure I M (g t)) := by
  have hq : LocallySmoothOn (fun _ : ℝ => q) (Icc a b) := by
    intro z _
    exact ⟨univ, Filter.univ_mem, fun p => q.inner p.2,
      (q.contMDiff.comp contMDiff_snd).contMDiffOn, fun _ _ _ => rfl⟩
  have huK := hu.mono (prod_mono_right (hKV.trans hVW))
  have hcq := Integration.Measure.continuousOn_setIntegral_moving_volume_compact
    hq isCompact_Icc q hK huK
  have hcg := Integration.Measure.continuousOn_setIntegral_moving_volume_relativelyCompact
    hg isCompact_Icc q hV hW hVW hu
  have he := (compact_cylinder_power_integral q hab (by norm_num : (0 : ℝ) ≤ 1) hK huK).2
  simp only [Real.rpow_one] at he
  rw [he, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hcq.integrableOn_Icc)
    (((intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hcg.integrableOn_Icc).const_mul _)
  intro t ht
  have hus : ContinuousOn (u t) W := hu.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun x hx => ⟨ht, hx⟩)
  have hc := Integration.Measure.setIntegral_le_of_local_metric_comparison (g t) q hK hC
    (hmetric t ht) (hus.mono (hKV.trans hVW)) (fun x hx => hu0 t ht x (hVW (hKV hx)))
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g t)
  have hi : IntegrableOn (u t) V (riemannianVolumeMeasure I M (g t)) :=
    (hus.integrableOn_compact hW).mono_set hVW
  apply hc.trans (mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _))
  apply setIntegral_mono_set hi _ (Eventually.of_forall hKV)
  filter_upwards [ae_restrict_mem hV] with x hx
  exact hu0 t ht x (hVW hx)

end RicciFlow.Analysis.Parabolic
