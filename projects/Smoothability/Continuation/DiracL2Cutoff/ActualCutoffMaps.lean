import Continuation.DiracL2Cutoff.ActualL2Bound

/-! Actual L2 cutoff maps and exact compatibility with the original H1 inclusion. -/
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

private theorem positiveNativeL2ChartValue_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ψ : Spin4.PositiveSmoothL2 Cₛ s.metric,
      ‖smoothChartL2 I s.metric c d χ.contMDiff hc hd ψ‖ ≤
        K * ‖(Spin4.positiveSmoothEmbedding Cₛ s.metric).toLinearMap ψ‖ := by
  obtain ⟨K, hK, h⟩ := exists_positiveNativeChartValue_L2_bound s c d χ hc hd
  exact ⟨K, hK, fun ψ => by
    simpa only [LinearIsometry.coe_toLinearMap, LinearIsometry.norm_map] using h ψ⟩

/-- The bounded complex-linear extension of the literal positive cutoff chart
map from the original L2 completion to the ordinary Euclidean L2 space. -/
def positiveNativeL2ChartValue :
    Spin4.PositiveL2Space Cₛ s.metric →L[ℂ]
      Lp Spin4.positiveSpinors 2 (volume : Measure EuStd) :=
  DiracH1CutoffJets.extension
    (S := Spin4.PositiveSmoothL2 Cₛ s.metric)
    (X := Spin4.PositiveL2Space Cₛ s.metric)
    (W := Lp Spin4.positiveSpinors 2 (volume : Measure EuStd))
    (Spin4.positiveSmoothEmbedding Cₛ s.metric).toLinearMap
    (smoothChartL2 I s.metric c d χ.contMDiff hc hd)

/-- The actual L2 extension retains every original smooth chart value exactly. -/
theorem positiveNativeL2ChartValue_smooth (ψ : Spin4.PositiveSmoothL2 Cₛ s.metric) :
    positiveNativeL2ChartValue s c d χ hc hd (Spin4.positiveSmoothEmbedding Cₛ s.metric ψ) =
      smoothChartL2 I s.metric c d χ.contMDiff hc hd ψ :=
  DiracH1CutoffJets.extension_smooth
    (S := Spin4.PositiveSmoothL2 Cₛ s.metric)
    (X := Spin4.PositiveL2Space Cₛ s.metric)
    (W := Lp Spin4.positiveSpinors 2 (volume : Measure EuStd))
    (Spin4.positiveSmoothEmbedding Cₛ s.metric).toLinearMap
    (smoothChartL2 I s.metric c d χ.contMDiff hc hd)
    (Spin4.denseRange_positiveSmoothEmbedding Cₛ s.metric)
    (positiveNativeL2ChartValue_bound s c d χ hc hd) ψ

/-- Genuine smooth restrictions determine this L2 cutoff map uniquely. -/
theorem positiveNativeL2ChartValue_unique
    (T : Spin4.PositiveL2Space Cₛ s.metric →L[ℂ]
      Lp Spin4.positiveSpinors 2 (volume : Measure EuStd))
    (hT : ∀ ψ : Spin4.PositiveSmoothL2 Cₛ s.metric,
      T (Spin4.positiveSmoothEmbedding Cₛ s.metric ψ) =
        smoothChartL2 I s.metric c d χ.contMDiff hc hd ψ) :
    T = positiveNativeL2ChartValue s c d χ hc hd :=
  DiracH1CutoffJets.extension_unique
    (S := Spin4.PositiveSmoothL2 Cₛ s.metric)
    (X := Spin4.PositiveL2Space Cₛ s.metric)
    (W := Lp Spin4.positiveSpinors 2 (volume : Measure EuStd))
    (Spin4.positiveSmoothEmbedding Cₛ s.metric).toLinearMap
    (smoothChartL2 I s.metric c d χ.contMDiff hc hd)
    (Spin4.denseRange_positiveSmoothEmbedding Cₛ s.metric)
    (positiveNativeL2ChartValue_bound s c d χ hc hd) T hT

private theorem negativeNativeL2ChartValue_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ψ : Spin4.NegativeSmoothL2 Cₛ s.metric,
      ‖smoothChartL2 I s.metric c d χ.contMDiff hc hd ψ‖ ≤
        K * ‖(Spin4.negativeSmoothEmbedding Cₛ s.metric).toLinearMap ψ‖ := by
  obtain ⟨K, hK, h⟩ := exists_negativeNativeChartValue_L2_bound s c d χ hc hd
  exact ⟨K, hK, fun ψ => by
    simpa only [LinearIsometry.coe_toLinearMap, LinearIsometry.norm_map] using h ψ⟩

/-- The bounded complex-linear extension of the literal negative cutoff chart
map from the original L2 completion to the ordinary Euclidean L2 space. -/
def negativeNativeL2ChartValue :
    Spin4.NegativeL2Space Cₛ s.metric →L[ℂ]
      Lp Spin4.negativeSpinors 2 (volume : Measure EuStd) :=
  DiracH1CutoffJets.extension
    (S := Spin4.NegativeSmoothL2 Cₛ s.metric)
    (X := Spin4.NegativeL2Space Cₛ s.metric)
    (W := Lp Spin4.negativeSpinors 2 (volume : Measure EuStd))
    (Spin4.negativeSmoothEmbedding Cₛ s.metric).toLinearMap
    (smoothChartL2 I s.metric c d χ.contMDiff hc hd)

/-- The actual L2 extension retains every original smooth chart value exactly. -/
theorem negativeNativeL2ChartValue_smooth (ψ : Spin4.NegativeSmoothL2 Cₛ s.metric) :
    negativeNativeL2ChartValue s c d χ hc hd (Spin4.negativeSmoothEmbedding Cₛ s.metric ψ) =
      smoothChartL2 I s.metric c d χ.contMDiff hc hd ψ :=
  DiracH1CutoffJets.extension_smooth
    (S := Spin4.NegativeSmoothL2 Cₛ s.metric)
    (X := Spin4.NegativeL2Space Cₛ s.metric)
    (W := Lp Spin4.negativeSpinors 2 (volume : Measure EuStd))
    (Spin4.negativeSmoothEmbedding Cₛ s.metric).toLinearMap
    (smoothChartL2 I s.metric c d χ.contMDiff hc hd)
    (Spin4.denseRange_negativeSmoothEmbedding Cₛ s.metric)
    (negativeNativeL2ChartValue_bound s c d χ hc hd) ψ

/-- Genuine smooth restrictions determine this L2 cutoff map uniquely. -/
theorem negativeNativeL2ChartValue_unique
    (T : Spin4.NegativeL2Space Cₛ s.metric →L[ℂ]
      Lp Spin4.negativeSpinors 2 (volume : Measure EuStd))
    (hT : ∀ ψ : Spin4.NegativeSmoothL2 Cₛ s.metric,
      T (Spin4.negativeSmoothEmbedding Cₛ s.metric ψ) =
        smoothChartL2 I s.metric c d χ.contMDiff hc hd ψ) :
    T = negativeNativeL2ChartValue s c d χ hc hd :=
  DiracH1CutoffJets.extension_unique
    (S := Spin4.NegativeSmoothL2 Cₛ s.metric)
    (X := Spin4.NegativeL2Space Cₛ s.metric)
    (W := Lp Spin4.negativeSpinors 2 (volume : Measure EuStd))
    (Spin4.negativeSmoothEmbedding Cₛ s.metric).toLinearMap
    (smoothChartL2 I s.metric c d χ.contMDiff hc hd)
    (Spin4.denseRange_negativeSmoothEmbedding Cₛ s.metric)
    (negativeNativeL2ChartValue_bound s c d χ hc hd) T hT

variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ s.smoothFrameLiftCover.cover (b j))
attribute [local instance] positiveEnergyH1Inner positiveEnergyL2Inner
  positiveEnergyTargetInner positiveEnergyH1Complete
  negativeEnergyH1Inner negativeEnergyL2Inner negativeEnergyTargetInner negativeEnergyH1Complete

/-- The previously verified H1 chart value factors through the original L2 inclusion. -/
theorem positiveNativeH1ChartValue_eq_L2_comp_inclusion :
    positiveNativeH1ChartValue s ρ a b ha hb c d χ hc hd =
      (positiveNativeL2ChartValue s c d χ hc hd).comp
        (inclusion I s.metric ρ a b ha hb) :=
  (positiveNativeH1ChartValue_unique s ρ a b ha hb c d χ hc hd
    ((positiveNativeL2ChartValue s c d χ hc hd).comp
      (inclusion I s.metric ρ a b ha hb))
    (fun ψ => positiveNativeL2ChartValue_smooth s c d χ hc hd ψ)).symm

/-- The previously verified H1 chart value factors through the original L2 inclusion. -/
theorem negativeNativeH1ChartValue_eq_L2_comp_inclusion :
    negativeNativeH1ChartValue s ρ a b ha hb c d χ hc hd =
      (negativeNativeL2ChartValue s c d χ hc hd).comp
        (inclusion I s.metric ρ a b ha hb) :=
  (negativeNativeH1ChartValue_unique s ρ a b ha hb c d χ hc hd
    ((negativeNativeL2ChartValue s c d χ hc hd).comp
      (inclusion I s.metric ρ a b ha hb))
    (fun ψ => negativeNativeL2ChartValue_smooth s c d χ hc hd ψ)).symm

end Smoothability.SpinSpinCCompatibility
