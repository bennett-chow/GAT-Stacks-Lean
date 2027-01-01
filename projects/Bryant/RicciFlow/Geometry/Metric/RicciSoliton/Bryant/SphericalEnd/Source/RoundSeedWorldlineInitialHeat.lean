/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedWorldlineDistance
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedHeatTest
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedChartPairing
import RicciFlow.Geometry.Metric.Family.CompactTestLaplacianBound

/-! # The original pointed heat rows attain compact smooth initial data -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold Bamler
open Bamler.MetricFlow RicciFlow.Geometry DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Metric.Family
open scoped Topology NNReal Manifold ContDiff ENNReal
universe u
namespace BryantBlueprint.RoundWorldlineChart
private abbrev Cyl := (𝓡 3).prod 𝓘(ℝ, ℝ)
variable {V : MetricFlowPair.{u} (Iic (0 : ℝ))} (C : RoundWorldlineChart V)

theorem mem_openTimes {s : ℝ} (hs : s < 0) : s ∈ C.chart.openTimes := by
  have h : C.chart.times ∈ 𝓝 s := C.times_eq.symm ▸ isOpen_Iio.mem_nhds hs
  exact ⟨mem_of_mem_nhds h, mem_nhdsWithin_of_mem_nhds h⟩

/-- Uniform first-order initial-time bound for the original flow's actual transition
measures in the synchronized coordinates. Its constant works for all past and future
times and all spatial poles on a fixed compact negative time slab. -/
theorem initial_heat_error {H : ℝ≥0} (hV : V.flow.IsHConcentrated H)
    (hI : V.times.OrdConnected) (hl : ∀ t ∈ V.times, ∃ r ∈ V.times, r < t)
    {a b : ℝ} (hab : a < b) (hb : b < 0) {f : RoundCylinder → ℝ}
    (hf : ContMDiff Cyl 𝓘(ℝ, ℝ) ∞ f) (hK : HasCompactSupport f) :
    ∃ L ≥ (0 : ℝ), ∀ (s : Iio (0 : ℝ)) (_hs : (s : ℝ) ∈ Icc a b) (r : ℝ)
      (_hr : r ∈ Icc (s : ℝ) b) (x : RoundCylinder),
      |kernelEvolutionIn C.coordinates s f r x - f x| ≤ L * (r - s) := by
  let ψ := f ∘ C.coord
  have hψ : ContMDiff (𝓡 C.chart.dim) 𝓘(ℝ, ℝ) ∞ ψ := hf.comp C.coord.contMDiff
  have hKψ : HasCompactSupport ψ := hK.comp_homeomorph C.coord.toHomeomorph
  have hg := C.chart.isRicciFlowOn.locallySmooth a (C.negTime ⟨a, hab.trans hb⟩).2
    b (C.negTime ⟨b, hb⟩).2 hab.le
  obtain ⟨L, hL, hΔ⟩ := exists_uniform_abs_laplacian_bound_of_compact_test C.chart.metric
    isCompact_Icc (uniqueDiffOn_Icc hab) hg hψ hKψ
  refine ⟨L, hL, ?_⟩
  intro s hs r hr x
  rcases hr.1.eq_or_lt with h | h
  · subst r
    rw [kernelEvolutionIn_initial, sub_self, abs_zero, sub_self, mul_zero]
  let T := C.negTime ⟨r, hr.2.trans_lt hb⟩
  let p := C.coord.symm x
  let z := C.chart.toSpaceTime (p, T)
  let a' := a - 1
  have ha' : a' < a := sub_lt_self _ zero_lt_one
  have hs' : (s : ℝ) ∈ Ioo a' (T : ℝ) := ⟨ha'.trans_le hs.1, h⟩
  have hi : Ico a' (T : ℝ) ⊆ C.chart.openTimes := fun q hq =>
    C.mem_openTimes (hq.2.trans (hr.2.trans_lt hb))
  have hv := localAdjointRow_regularPartHeatKernel hV hI hl C.chart p T (hs'.1.trans h) hi
  have hpair := hv.abs_integral_mul_sub_le (C.chart.isRicciFlowOn.locallySmooth a'
    (hi ⟨le_rfl, hs'.1.trans h⟩).1 T T.2 (hs'.1.trans h).le)
    hs' ψ hψ hKψ hL (fun q hq => hΔ q ⟨hs.1.trans hq.1, hq.2.le.trans hr.2⟩)
  have hident := integral_chart_weight_mul hI hl C.chart z ⟨s, C.negative_subset s.2⟩
    (C.mem_openTimes s.2) h ψ (fun _ => 1)
  simp only [mul_one] at hident
  have hext : Function.extend (C.chart.slice (C.negTime s)) ψ 0 =
      fun y => f ((C.coordinates s).symm y) := by
    funext y
    obtain ⟨v, rfl⟩ := C.onto (C.negTime s) y
    rw [(C.chart.injective_slice _).extend_apply]
    change f (C.coord v) = f (C.coord ((C.sliceHomeomorph s).symm (C.sliceHomeomorph s v)))
    rw [Homeomorph.symm_apply_apply]
  change |(∫ y, _ ∂_) - ψ p| ≤ _ at hpair
  rw [← hident] at hpair
  change |(∫ y, Function.extend (C.chart.slice (C.negTime s)) ψ 0 y ∂_) - ψ p| ≤ _ at hpair
  rw [hext] at hpair
  change |kernelEvolutionIn C.coordinates s f r x - f x| ≤ _
  unfold kernelEvolutionIn
  rw [dite_eq_left (show r ∈ Iio (0 : ℝ) ∧ (s : ℝ) ≤ r from ⟨hr.2.trans_lt hb, h.le⟩)]
  have hp : ψ p = f x := congrArg f (C.coord.apply_symm_apply x)
  rw [hp] at hpair
  exact hpair

end BryantBlueprint.RoundWorldlineChart
