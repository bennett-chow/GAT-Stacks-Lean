/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Holder.BlowupLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Compact convergence under continuous contractions and integration -/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace DifferentialGeometry.HarmonicRadius

theorem compactConvergence_iff_tendsto_prod {X Y : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [UniformSpace Y] {f : ℕ → X → Y} {g : X → Y} (hg : Continuous g) :
    (∀ K : Set X, IsCompact K → TendstoUniformlyOn f g atTop K) ↔
      ∀ x, Tendsto (fun p : ℕ × X => f p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (g x)) := by
  rw [← tendstoLocallyUniformly_iff_forall_isCompact, tendstoLocallyUniformly_iff_forall_tendsto]
  refine forall_congr' fun x => ?_
  have hx : Tendsto (fun p : ℕ × X => g p.2) (atTop ×ˢ 𝓝 x) (𝓝 (g x)) :=
    hg.continuousAt.tendsto.comp tendsto_snd
  exact ⟨hx.congr_uniformity, fun h => (Uniform.tendsto_nhds_left.1 hx).uniformity_trans
    (Uniform.tendsto_nhds_right.1 h)⟩

theorem tendsto_integral_on_compact_of_uniform {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] {K : Set X} (hK : IsCompact K) {f : ℕ → X → ℝ} {g : X → ℝ}
    (hcont : ∀ᶠ s in atTop, ContinuousOn (f s) K) (hg : ContinuousOn g K)
    (h : TendstoUniformlyOn f g atTop K) :
    Tendsto (fun s => ∫ x in K, f s x ∂μ) atTop (𝓝 (∫ x in K, g x ∂μ)) := by
  have : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := μ)⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg
  apply tendsto_integral_filter_of_norm_le_const
  · exact hcont.mono fun s hs => hs.aestronglyMeasurable hK.measurableSet
  · refine ⟨C + 1, ?_⟩
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h 1 zero_lt_one] with s hs
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    apply (show ‖f s x‖ ≤ ‖g x‖ + dist (g x) (f s x) by
      simpa only [dist_zero_left] using dist_triangle (0 : ℝ) (g x) (f s x)).trans
    exact add_le_add (hC x hx) (hs x hx).le
  · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx using h.tendsto_at hx

end DifferentialGeometry.HarmonicRadius
