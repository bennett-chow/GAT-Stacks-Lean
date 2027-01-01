import Continuation.DiracSupportedGraph.ActualLocalizedL2
import Continuation.DiracSupportedGraph.ScalarMultiplierIdentities
/-! Exact original nested localizations, local faithfulness and L2 convergence. -/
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

omit [I.Boundaryless] in
/-- An actual outer cutoff fixes the original localized positive L2 section. -/
theorem positiveNativeL2Multiplier_nested (η : C^∞⟮I, M; ℝ⟯)
    (he : ∀ x ∈ tsupport (χ : M → ℝ), η x = 1)
    (u : Spin4.PositiveL2Space Cₛ s.metric) :
    positiveNativeL2Multiplier s η (positiveNativeL2Multiplier s χ u) =
      positiveNativeL2Multiplier s χ u :=
  HermitianScalarMultiplier.multiplierL2_nested
    I (riemannianVolumeMeasure I M s.metric) χ.contMDiff η.contMDiff he u

omit [I.Boundaryless] in
/-- Original smooth sections with the genuine support condition are fixed in original L2. -/
theorem positiveNativeL2Multiplier_fixed_smooth
    (ψ : Spin4.PositiveSmoothL2 Cₛ s.metric)
    (he : ∀ x ∈ tsupport (fun x => ‖toSection I _ ψ x‖), χ x = 1) :
    positiveNativeL2Multiplier s χ (Spin4.positiveSmoothEmbedding Cₛ s.metric ψ) =
      Spin4.positiveSmoothEmbedding Cₛ s.metric ψ :=
  HermitianScalarMultiplier.multiplierL2_fixed_smooth_of_one_on_tsupport
    I (riemannianVolumeMeasure I M s.metric) χ.contMDiff ψ he

/-- The actual chart map is faithful on sections fixed by the same actual cutoff. -/
theorem positiveNativeL2ChartValue_eq_of_fixed
    {u v : Spin4.PositiveL2Space Cₛ s.metric}
    (hu : positiveNativeL2Multiplier s χ u = u)
    (hv : positiveNativeL2Multiplier s χ v = v)
    (hQ : positiveNativeL2ChartValue s c d χ hc hd u =
      positiveNativeL2ChartValue s c d χ hc hd v) : u = v := by
  obtain ⟨B, _, hb⟩ := exists_positiveNativeL2Multiplier_norm_le_chart s c d χ hc hd
  exact DiracSupportedGraph.eq_of_fixed_of_chart_eq
    (positiveNativeL2Multiplier s χ) (positiveNativeL2ChartValue s c d χ hc hd) B hb hu hv hQ

/-- Actual chart convergence on one fixed local part implies convergence in the original L2. -/
theorem positiveNativeL2_tendsto_of_fixed_chart_tendsto
    {α : Type*} {l : Filter α} (u : α → Spin4.PositiveL2Space Cₛ s.metric)
    (v : Spin4.PositiveL2Space Cₛ s.metric)
    (hu : ∀ᶠ n in l, positiveNativeL2Multiplier s χ (u n) = u n)
    (hv : positiveNativeL2Multiplier s χ v = v)
    (hQ : Tendsto (fun n => positiveNativeL2ChartValue s c d χ hc hd (u n)) l
      (𝓝 (positiveNativeL2ChartValue s c d χ hc hd v))) : Tendsto u l (𝓝 v) := by
  obtain ⟨B, _, hb⟩ := exists_positiveNativeL2Multiplier_norm_le_chart s c d χ hc hd
  exact DiracSupportedGraph.tendsto_of_fixed_chart_tendsto
    (positiveNativeL2Multiplier s χ) (positiveNativeL2ChartValue s c d χ hc hd) B hb u v hu hv hQ

omit [I.Boundaryless] in
/-- An actual outer cutoff fixes the original localized negative L2 section. -/
theorem negativeNativeL2Multiplier_nested (η : C^∞⟮I, M; ℝ⟯)
    (he : ∀ x ∈ tsupport (χ : M → ℝ), η x = 1)
    (u : Spin4.NegativeL2Space Cₛ s.metric) :
    negativeNativeL2Multiplier s η (negativeNativeL2Multiplier s χ u) =
      negativeNativeL2Multiplier s χ u :=
  HermitianScalarMultiplier.multiplierL2_nested
    I (riemannianVolumeMeasure I M s.metric) χ.contMDiff η.contMDiff he u

omit [I.Boundaryless] in
/-- Original smooth sections with the genuine support condition are fixed in original L2. -/
theorem negativeNativeL2Multiplier_fixed_smooth
    (ψ : Spin4.NegativeSmoothL2 Cₛ s.metric)
    (he : ∀ x ∈ tsupport (fun x => ‖toSection I _ ψ x‖), χ x = 1) :
    negativeNativeL2Multiplier s χ (Spin4.negativeSmoothEmbedding Cₛ s.metric ψ) =
      Spin4.negativeSmoothEmbedding Cₛ s.metric ψ :=
  HermitianScalarMultiplier.multiplierL2_fixed_smooth_of_one_on_tsupport
    I (riemannianVolumeMeasure I M s.metric) χ.contMDiff ψ he

/-- The actual chart map is faithful on sections fixed by the same actual cutoff. -/
theorem negativeNativeL2ChartValue_eq_of_fixed
    {u v : Spin4.NegativeL2Space Cₛ s.metric}
    (hu : negativeNativeL2Multiplier s χ u = u)
    (hv : negativeNativeL2Multiplier s χ v = v)
    (hQ : negativeNativeL2ChartValue s c d χ hc hd u =
      negativeNativeL2ChartValue s c d χ hc hd v) : u = v := by
  obtain ⟨B, _, hb⟩ := exists_negativeNativeL2Multiplier_norm_le_chart s c d χ hc hd
  exact DiracSupportedGraph.eq_of_fixed_of_chart_eq
    (negativeNativeL2Multiplier s χ) (negativeNativeL2ChartValue s c d χ hc hd) B hb hu hv hQ

/-- Actual chart convergence on one fixed local part implies convergence in the original L2. -/
theorem negativeNativeL2_tendsto_of_fixed_chart_tendsto
    {α : Type*} {l : Filter α} (u : α → Spin4.NegativeL2Space Cₛ s.metric)
    (v : Spin4.NegativeL2Space Cₛ s.metric)
    (hu : ∀ᶠ n in l, negativeNativeL2Multiplier s χ (u n) = u n)
    (hv : negativeNativeL2Multiplier s χ v = v)
    (hQ : Tendsto (fun n => negativeNativeL2ChartValue s c d χ hc hd (u n)) l
      (𝓝 (negativeNativeL2ChartValue s c d χ hc hd v))) : Tendsto u l (𝓝 v) := by
  obtain ⟨B, _, hb⟩ := exists_negativeNativeL2Multiplier_norm_le_chart s c d χ hc hd
  exact DiracSupportedGraph.tendsto_of_fixed_chart_tendsto
    (negativeNativeL2Multiplier s χ) (negativeNativeL2ChartValue s c d χ hc hd) B hb u v hu hv hQ

end Smoothability.SpinSpinCCompatibility
