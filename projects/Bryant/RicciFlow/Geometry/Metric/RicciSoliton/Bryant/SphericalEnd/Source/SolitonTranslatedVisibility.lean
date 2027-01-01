/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedChartPairing
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedHeatTest
import RicciFlow.Bamler.MetricFlow.EventMassTransfer

/-! # Distinguished positive mass in every smoothly controlled translated ball -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold Bamler Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.Integral.Measure RicciFlow.Geometry
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology Manifold ContDiff ENNReal NNReal
universe u
namespace BryantBlueprint.SteadyTranslation
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- A chart-local initial test for an actual transition row. No full-slice
chart, global metric control, or limit probability is assumed. -/
theorem half_mass_of_chart_cutoff {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (hI : I.OrdConnected) (hl : ∀ t ∈ I, ∃ r ∈ I, r < t) (φ : F.RegularChart)
    (p : φ.Carrier) (T : φ.times) (s : I) {a : ℝ} (hs : (s : ℝ) ∈ Ioo a (T : ℝ))
    (hi : Ico a (T : ℝ) ⊆ φ.openTimes) (χ : φ.Carrier → ℝ)
    (hχ : ContMDiff (𝓡 φ.dim) 𝓘(ℝ) ∞ χ) (hc : HasCompactSupport χ)
    (hb : ∀ y, χ y ∈ Icc (0 : ℝ) 1) (hp : χ p = 1) {A : Set (F.Slice s)}
    (hA : MeasurableSet A)
    (hmem : ∀ y, χ y ≠ 0 → φ.slice ⟨s, (hi ⟨hs.1.le, hs.2⟩).1⟩ y ∈ A)
    {C : ℝ} (hC : 0 ≤ C) (hΔ : ∀ r ∈ Ico (s : ℝ) (T : ℝ), ∀ y,
      |sliceLaplacian φ.metric r χ y| ≤ C) (hsmall : C * ((T : ℝ) - s) ≤ 1 / 2) :
    1 / 2 ≤ (F.kernel s ⟨T,φ.times_subset T.2⟩ hs.2.le (φ.slice T p)).real A := by
  classical
  let x := φ.toSpaceTime (p,T)
  let e := φ.slice ⟨(s : ℝ),(hi ⟨hs.1.le,hs.2⟩).1⟩
  let ν := F.kernel s x.time hs.2.le x.point
  let : IsProbabilityMeasure ν := (F.markov s x.time hs.2.le).isProbabilityMeasure x.point
  let u : F.Slice s → ℝ := Function.extend e χ 0
  have h0 : ∀ y, 0 ≤ u y ∧ u y ≤ (A.indicator (fun _ => (1 : ℝ)) y) := by
    intro y
    by_cases hy : y ∈ range e
    · obtain ⟨z,rfl⟩ := hy
      change 0 ≤ Function.extend e χ 0 (e z) ∧ _
      rw [show u (e z) = χ z from (φ.injective_slice _).extend_apply _ _ _,
        (φ.injective_slice _).extend_apply]
      refine ⟨(hb z).1, ?_⟩
      by_cases he : χ z = 0
      · rw [he]
        exact indicator_nonneg (fun _ _ => zero_le_one) _
      · rw [indicator_of_mem (hmem z he)]
        exact (hb z).2
    · have hr : u y = 0 := Function.extend_apply' _ _ _ hy
      rw [hr]
      exact ⟨le_rfl, indicator_nonneg (fun _ _ => zero_le_one) _⟩
  have hv := localAdjointRow_regularPartHeatKernel hF hI hl φ p T (hs.1.trans hs.2) hi
  have hpair := hv.abs_integral_mul_sub_le (φ.isRicciFlowOn.locallySmooth a
    (hi ⟨le_rfl,hs.1.trans hs.2⟩).1 T T.2 (hs.1.trans hs.2).le) hs χ hχ hc hC hΔ
  have he := integral_chart_weight_mul hI hl φ x s (hi ⟨hs.1.le,hs.2⟩) hs.2 χ (fun _ => 1)
  simp only [mul_one] at he
  rw [← he, hp] at hpair
  have hlow : 1 / 2 ≤ ∫ y, u y ∂ν := by linarith [abs_le.mp hpair |>.1]
  refine hlow.trans ?_
  rw [← integral_indicator_one hA]
  exact integral_mono_of_nonneg (Eventually.of_forall fun y => (h0 y).1)
    (integrable_const (1 : ℝ) |>.indicator hA) (Eventually.of_forall fun y => (h0 y).2)

/-- A uniform later-time distance and positive mass on any visible marked set
give an explicit earlier-time lower mass, independent of the stage. -/
theorem conjugate_mass_of_bounded_distance (μ : F.ConjugateHeatFlow)
    (s t : I) (hst : s < t) {τ : ℝ} (hτ : 0 < τ) (hgap : τ ≤ (t : ℝ) - s)
    (x : F.Slice t) {A : Set (F.Slice s)} (hA : MeasurableSet A)
    (hrow : 1 / 2 ≤ (F.kernel s t hst.le x).real A)
    {B : Set (F.Slice t)} (hB : MeasurableSet B) {R : ℝ} (hR : 0 ≤ R)
    (hD : ∀ y ∈ B, dist x y ≤ R) :
    ENNReal.ofReal (gaussianProfile (-(R / Real.sqrt τ))) * (μ.probability t).toMeasure B ≤
      (μ.probability s).toMeasure A := by
  rw [μ.reproduction s t hst.le, Measure.bind_apply hA (F.kernel s t hst.le).aemeasurable]
  calc
    _ = ∫⁻ y in B, ENNReal.ofReal (gaussianProfile (-(R / Real.sqrt τ)))
        ∂(μ.probability t).toMeasure := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ y in B, (F.kernel s t hst.le y) A ∂(μ.probability t).toMeasure := by
      apply setLIntegral_mono' hB
      intro y hy
      have hh := F.gaussianProfile_sub_dist_le_kernel_real s t hst hA x y
        (a := 0) (gaussianProfile_zero ▸ hrow)
      have hdiv := div_le_div₀ hR (hD y hy) (Real.sqrt_pos.mpr hτ) (Real.sqrt_le_sqrt hgap)
      rw [zero_sub] at hh
      have hle := (strictMono_gaussianProfile.monotone (neg_le_neg hdiv)).trans hh
      exact (ENNReal.ofReal_le_ofReal hle).trans_eq (ofReal_measureReal (measure_ne_top _ _))
    _ ≤ _ := setLIntegral_le_lintegral _ _

end BryantBlueprint.SteadyTranslation
