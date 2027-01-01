import Continuation.DiracSupportedGraph.ActualLocalizationIdentities
import Continuation.DiracSupportedGraph.SmoothChartLocalization
/-! Completed original chart-localization identities for nested scalar cutoffs. -/
noncomputable section
open Bundle Set Filter MeasureTheory IndexTheory.Index
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology IndexTheory.Index.ComplexSmoothSections
namespace Smoothability.SpinSpinCCompatibility
attribute [local instance] energyResolventCompatibility_positive_norm
  energyResolventCompatibility_positive_inner energyResolventCompatibility_positive_real
  energyResolventCompatibility_negative_norm energyResolventCompatibility_negative_inner
  energyResolventCompatibility_negative_real
attribute [local instance] H1Compatibility_local_1 H1Compatibility_local_2
  H1Compatibility_local_3 H1Compatibility_local_4 H1Compatibility_local_5
  H1Compatibility_local_6 H1Compatibility_local_7 H1Compatibility_local_8
  H1Compatibility_local_9 H1Compatibility_local_10 H1Compatibility_local_11
  H1Compatibility_local_12 H1Compatibility_local_13 H1Compatibility_local_14
  H1Compatibility_local_15
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] (s : TangentSpinLift I M)
private local instance cutoffL2Borel : MeasurableSpace M := borel M
private local instance cutoffL2BorelSpace : BorelSpace M := ⟨rfl⟩
open HermitianSectionL2 HermitianSectionH1 HermitianSectionChartL2

local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)
variable (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
  (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
  (hd : tsupport (χ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)

/-- The outer chart map of the actual inner localization is exactly the original inner chart map. -/
theorem positiveNativeL2ChartValue_localized
    (η : C^∞⟮I, M; ℝ⟯)
    (hηc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source)
    (hηd : tsupport (η : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)
    (he : ∀ x ∈ tsupport (χ : M → ℝ), η x = 1)
    (u : Spin4.PositiveL2Space Cₛ s.metric) :
    positiveNativeL2ChartValue s c d η hηc hηd (positiveNativeL2Multiplier s χ u) =
      positiveNativeL2ChartValue s c d χ hc hd u := by
  apply isClosed_property (Spin4.denseRange_positiveSmoothEmbedding Cₛ s.metric)
    (isClosed_eq ((positiveNativeL2ChartValue s c d η hηc hηd).continuous.comp
      (positiveNativeL2Multiplier s χ).continuous)
      (positiveNativeL2ChartValue s c d χ hc hd).continuous)
  intro ψ
  simp only [Function.comp_apply, positiveNativeL2Multiplier_smooth,
    positiveNativeL2ChartValue_smooth]
  exact LocalizedReconstruction.smoothChartL2_smoothMultiplier I s.metric c d
    χ.contMDiff hc hd η.contMDiff hηc hηd he ψ

/-- The outer chart map of the actual inner localization is exactly the original inner chart map. -/
theorem negativeNativeL2ChartValue_localized
    (η : C^∞⟮I, M; ℝ⟯)
    (hηc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source)
    (hηd : tsupport (η : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)
    (he : ∀ x ∈ tsupport (χ : M → ℝ), η x = 1)
    (u : Spin4.NegativeL2Space Cₛ s.metric) :
    negativeNativeL2ChartValue s c d η hηc hηd (negativeNativeL2Multiplier s χ u) =
      negativeNativeL2ChartValue s c d χ hc hd u := by
  apply isClosed_property (Spin4.denseRange_negativeSmoothEmbedding Cₛ s.metric)
    (isClosed_eq ((negativeNativeL2ChartValue s c d η hηc hηd).continuous.comp
      (negativeNativeL2Multiplier s χ).continuous)
      (negativeNativeL2ChartValue s c d χ hc hd).continuous)
  intro ψ
  simp only [Function.comp_apply, negativeNativeL2Multiplier_smooth,
    negativeNativeL2ChartValue_smooth]
  exact LocalizedReconstruction.smoothChartL2_smoothMultiplier I s.metric c d
    χ.contMDiff hc hd η.contMDiff hηc hηd he ψ

/-- Supported original smooth sections converging in the actual outer chart
converge in original L2 to the actual inner localization. Both fixed-point laws are produced. -/
theorem positiveNativeL2_smooth_tendsto_localized
    (η : C^∞⟮I, M; ℝ⟯)
    (hηc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source)
    (hηd : tsupport (η : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)
    (he : ∀ x ∈ tsupport (χ : M → ℝ), η x = 1)
    (u : Spin4.PositiveL2Space Cₛ s.metric)
    {α : Type*} {l : Filter α} (ψ : α → Spin4.PositiveSmoothL2 Cₛ s.metric)
    (hψ : ∀ᶠ n in l, ∀ x ∈ tsupport (fun x => ‖toSection I _ (ψ n) x‖), η x = 1)
    (hQ : Tendsto (fun n => smoothChartL2 I s.metric c d η.contMDiff hηc hηd (ψ n)) l
      (𝓝 (positiveNativeL2ChartValue s c d χ hc hd u))) :
    Tendsto (fun n => Spin4.positiveSmoothEmbedding Cₛ s.metric (ψ n)) l
      (𝓝 (positiveNativeL2Multiplier s χ u)) := by
  apply positiveNativeL2_tendsto_of_fixed_chart_tendsto s c d η hηc hηd
    (fun n => Spin4.positiveSmoothEmbedding Cₛ s.metric (ψ n))
    (positiveNativeL2Multiplier s χ u)
  · filter_upwards [hψ] with n hn
    exact positiveNativeL2Multiplier_fixed_smooth s η (ψ n) hn
  · exact positiveNativeL2Multiplier_nested s χ η he u
  · simpa only [positiveNativeL2ChartValue_smooth,
      positiveNativeL2ChartValue_localized s c d χ hc hd η hηc hηd he u] using hQ

/-- Supported original smooth sections converging in the actual outer chart
converge in original L2 to the actual inner localization. Both fixed-point laws are produced. -/
theorem negativeNativeL2_smooth_tendsto_localized
    (η : C^∞⟮I, M; ℝ⟯)
    (hηc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source)
    (hηd : tsupport (η : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)
    (he : ∀ x ∈ tsupport (χ : M → ℝ), η x = 1)
    (u : Spin4.NegativeL2Space Cₛ s.metric)
    {α : Type*} {l : Filter α} (ψ : α → Spin4.NegativeSmoothL2 Cₛ s.metric)
    (hψ : ∀ᶠ n in l, ∀ x ∈ tsupport (fun x => ‖toSection I _ (ψ n) x‖), η x = 1)
    (hQ : Tendsto (fun n => smoothChartL2 I s.metric c d η.contMDiff hηc hηd (ψ n)) l
      (𝓝 (negativeNativeL2ChartValue s c d χ hc hd u))) :
    Tendsto (fun n => Spin4.negativeSmoothEmbedding Cₛ s.metric (ψ n)) l
      (𝓝 (negativeNativeL2Multiplier s χ u)) := by
  apply negativeNativeL2_tendsto_of_fixed_chart_tendsto s c d η hηc hηd
    (fun n => Spin4.negativeSmoothEmbedding Cₛ s.metric (ψ n))
    (negativeNativeL2Multiplier s χ u)
  · filter_upwards [hψ] with n hn
    exact negativeNativeL2Multiplier_fixed_smooth s η (ψ n) hn
  · exact negativeNativeL2Multiplier_nested s χ η he u
  · simpa only [negativeNativeL2ChartValue_smooth,
      negativeNativeL2ChartValue_localized s c d χ hc hd η hηc hηd he u] using hQ

end Smoothability.SpinSpinCCompatibility
