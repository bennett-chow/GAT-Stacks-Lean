import Continuation.DiracL2Cutoff.All
import Continuation.DiracSupportedGraph.SmoothLocalizedReconstruction
import Continuation.DiracSupportedGraph.LocalizedConvergence

/-! Actual bounded scalar cutoffs and their completed local reverse estimate. -/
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

/-- The original scalar multiplier specialized to the actual positive spinor L2 completion. -/
def positiveNativeL2Multiplier :
    Spin4.PositiveL2Space Cₛ s.metric →L[ℂ] Spin4.PositiveL2Space Cₛ s.metric :=
  HermitianScalarMultiplier.multiplierL2 (F := Spin4.positiveSpinors) (V := V₊)
    I (riemannianVolumeMeasure I M s.metric) χ.contMDiff

omit [I.Boundaryless] in
/-- The completed multiplier retains the literal original smooth cutoff section. -/
theorem positiveNativeL2Multiplier_smooth (ψ : Spin4.PositiveSmoothL2 Cₛ s.metric) :
    positiveNativeL2Multiplier s χ (Spin4.positiveSmoothEmbedding Cₛ s.metric ψ) =
      Spin4.positiveSmoothEmbedding Cₛ s.metric
        (HermitianScalarMultiplier.smoothMultiplier I
          (riemannianVolumeMeasure I M s.metric) χ.contMDiff ψ) :=
  HermitianScalarMultiplier.multiplierL2_smooth
    I (riemannianVolumeMeasure I M s.metric) χ.contMDiff ψ

/-- A produced reverse-volume constant controls the actual completed localized section
by the already verified original cutoff chart map. No global chart injectivity is asserted. -/
theorem exists_positiveNativeL2Multiplier_norm_le_chart :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Spin4.PositiveL2Space Cₛ s.metric,
      ‖positiveNativeL2Multiplier s χ u‖ ≤ C * ‖positiveNativeL2ChartValue s c d χ hc hd u‖ := by
  obtain ⟨B, hB, hbound⟩ := LocalizedReconstruction.exists_smoothMultiplier_norm_le_chart
    (F := Spin4.positiveSpinors) (V := V₊) I s.metric c d χ.contMDiff hc hd
  refine ⟨B, hB, ?_⟩
  apply DiracSupportedGraph.norm_localization_le_of_dense
    (Spin4.positiveSmoothEmbedding Cₛ s.metric)
    (Spin4.denseRange_positiveSmoothEmbedding Cₛ s.metric)
    (positiveNativeL2Multiplier s χ) (positiveNativeL2ChartValue s c d χ hc hd) B
  intro ψ
  simpa only [positiveNativeL2Multiplier_smooth, LinearIsometry.norm_map,
    positiveNativeL2ChartValue_smooth] using hbound ψ

/-- The original scalar multiplier specialized to the actual negative spinor L2 completion. -/
def negativeNativeL2Multiplier :
    Spin4.NegativeL2Space Cₛ s.metric →L[ℂ] Spin4.NegativeL2Space Cₛ s.metric :=
  HermitianScalarMultiplier.multiplierL2 (F := Spin4.negativeSpinors) (V := V₋)
    I (riemannianVolumeMeasure I M s.metric) χ.contMDiff

omit [I.Boundaryless] in
/-- The completed multiplier retains the literal original smooth cutoff section. -/
theorem negativeNativeL2Multiplier_smooth (ψ : Spin4.NegativeSmoothL2 Cₛ s.metric) :
    negativeNativeL2Multiplier s χ (Spin4.negativeSmoothEmbedding Cₛ s.metric ψ) =
      Spin4.negativeSmoothEmbedding Cₛ s.metric
        (HermitianScalarMultiplier.smoothMultiplier I
          (riemannianVolumeMeasure I M s.metric) χ.contMDiff ψ) :=
  HermitianScalarMultiplier.multiplierL2_smooth
    I (riemannianVolumeMeasure I M s.metric) χ.contMDiff ψ

/-- A produced reverse-volume constant controls the actual completed localized section
by the already verified original cutoff chart map. No global chart injectivity is asserted. -/
theorem exists_negativeNativeL2Multiplier_norm_le_chart :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Spin4.NegativeL2Space Cₛ s.metric,
      ‖negativeNativeL2Multiplier s χ u‖ ≤ C * ‖negativeNativeL2ChartValue s c d χ hc hd u‖ := by
  obtain ⟨B, hB, hbound⟩ := LocalizedReconstruction.exists_smoothMultiplier_norm_le_chart
    (F := Spin4.negativeSpinors) (V := V₋) I s.metric c d χ.contMDiff hc hd
  refine ⟨B, hB, ?_⟩
  apply DiracSupportedGraph.norm_localization_le_of_dense
    (Spin4.negativeSmoothEmbedding Cₛ s.metric)
    (Spin4.denseRange_negativeSmoothEmbedding Cₛ s.metric)
    (negativeNativeL2Multiplier s χ) (negativeNativeL2ChartValue s c d χ hc hd) B
  intro ψ
  simpa only [negativeNativeL2Multiplier_smooth, LinearIsometry.norm_map,
    negativeNativeL2ChartValue_smooth] using hbound ψ

end Smoothability.SpinSpinCCompatibility
