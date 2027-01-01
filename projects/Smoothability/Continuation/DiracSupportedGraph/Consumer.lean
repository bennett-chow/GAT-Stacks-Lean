import Continuation.DiracSupportedGraph.All
/-! Actual receiving consumers for supported H1 Cauchy and localized L2 limits. -/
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
private local instance supportedBoundBorel : MeasurableSpace M := borel M
private local instance supportedBoundBorelSpace : BorelSpace M := ⟨rfl⟩
open HermitianSectionL2 HermitianSectionH1 HermitianSectionChartL2
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ s.smoothFrameLiftCover.cover (b j))
attribute [local instance] positiveEnergyH1Inner positiveEnergyL2Inner
  positiveEnergyTargetInner positiveEnergyH1Complete
  negativeEnergyH1Inner negativeEnergyL2Inner negativeEnergyTargetInner negativeEnergyH1Complete


open Spin4.ChartCoefficients4 Spin4.ChartCoefficientExtension4
open Spin4.FirstJetImage4 Spin4.CutoffSymbol4 FirstOrderGraphMollification
local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "Aₛ" => spinCConnectionForms s.smoothFrameLiftCover
local notation "qₛ" => metricCoframe s.smoothFrameLiftCover
local notation "hmₛ" => spinCCocycle_matchesCoframes s.smoothFrameLiftCover
local notation "Rₛ" => spinCFrameRegularity s.smoothFrameLiftCover
local notation "D₊" => Spin4.WeakDirac4.positiveTestOperator Aₛ s.metric qₛ hmₛ Rₛ


open Spin4.DiracChartEstimate4 Spin4.WeakChartTranspose4 ChartTestReconstruction
variable (c d : M) (η : C^∞⟮I, M; ℝ⟯)
  (hηc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source)
  (hηd : tsupport (η : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)

example
    (ψ : ℕ → Spin4.PositiveSmoothL2 Cₛ s.metric)
    (hηone : ∀ n x, x ∈ tsupport (fun y => ‖toSection I _ (ψ n) y‖) → η x = 1)
    (hv : CauchySeq (fun n => smoothChartL2 I s.metric c d η.contMDiff hηc hηd (ψ n)))
    (hd : ∀ j : Fin (Module.finrank ℝ E4), CauchySeq (fun n =>
      derivativeL2Linear I c d η.contMDiff hηc hηd (EuclideanSpace.single j 1)
        (toSection I _ (ψ n)))) :
    CauchySeq (fun n => smoothEmbeddingH1 I s.metric ρ a b ha hb (ψ n)) :=
  positiveNativeH1_cauchy_of_supported_firstJets
    s ρ a b ha hb c d η hηc hηd ψ hηone hv hd

example
    (ψ : ℕ → Spin4.NegativeSmoothL2 Cₛ s.metric)
    (hηone : ∀ n x, x ∈ tsupport (fun y => ‖toSection I _ (ψ n) y‖) → η x = 1)
    (hv : CauchySeq (fun n => smoothChartL2 I s.metric c d η.contMDiff hηc hηd (ψ n)))
    (hd : ∀ j : Fin (Module.finrank ℝ E4), CauchySeq (fun n =>
      derivativeL2Linear I c d η.contMDiff hηc hηd (EuclideanSpace.single j 1)
        (toSection I _ (ψ n)))) :
    CauchySeq (fun n => smoothEmbeddingH1 I s.metric ρ a b ha hb (ψ n)) :=
  negativeNativeH1_cauchy_of_supported_firstJets
    s ρ a b ha hb c d η hηc hηd ψ hηone hv hd

end Smoothability.SpinSpinCCompatibility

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

example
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
      (𝓝 (positiveNativeL2Multiplier s χ u)) :=
  positiveNativeL2_smooth_tendsto_localized
    s c d χ hc hd η hηc hηd he u ψ hψ hQ

example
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
      (𝓝 (negativeNativeL2Multiplier s χ u)) :=
  negativeNativeL2_smooth_tendsto_localized
    s c d χ hc hd η hηc hηd he u ψ hψ hQ

end Smoothability.SpinSpinCCompatibility
