import Continuation.DiracWeakCutoff.All

/-! Receiving consumers: the strongest image-partial limit for both actual chiralities. -/
noncomputable section
open Bundle Set Filter MeasureTheory IndexTheory.Index
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology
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
private local instance weakCutoffBorel : MeasurableSpace M := borel M
private local instance weakCutoffBorelSpace : BorelSpace M := ⟨rfl⟩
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

open Smoothability.DiracWeakCutoff Spin4.CompletedCutoff4
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)
local notation "H₋" => HermitianSectionH1.H1 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "H₊" => HermitianSectionH1.H1 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
variable (c d : M) (χ η : C^∞⟮I, M; ℝ⟯)
  (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
  (hd : tsupport (χ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)
  (hηc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source)
  (hηd : tsupport (η : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)
  (hη : ∀ᶠ x in 𝓝ˢ (tsupport (χ : M → ℝ)), η x = 1)
  {K : Set EuStd} (hK : IsCompact K)
  (hKΩ : K ⊆ chartCoefficientDomain
    (C := spinCCocycle s.smoothFrameLiftCover) c d)
  (hχK : (fun x => toEuclidean (extChartAt I c x)) '' tsupport (χ : M → ℝ) ⊆ K)
local notation "pa" => (fun j : Fin (Module.finrank ℝ E4) =>
  extendedPositiveCoefficient Aₛ s.metric qₛ c d hK hKΩ (some j))
local notation "pb" => extendedPositiveCoefficient Aₛ s.metric qₛ c d hK hKΩ none
local notation "Bχ" => positiveExtended (C := Cₛ) s.metric qₛ χ c d hK hKΩ
local notation "hBχ" => And.left (positiveExtended_properties Aₛ s.metric qₛ Rₛ χ c d hK hKΩ)
local notation "hBχc" =>
  And.left (And.right (positiveExtended_properties Aₛ s.metric qₛ Rₛ χ c d hK hKΩ))

include hη hχK in
example (u : H₊) (f : H₋)
    (hD : positiveNativeH1Dirac s ρ a b ha hb u = inclusion I s.metric ρ a b ha hb f)
    {κ : EuStd → ℝ} (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ)
    (hκn : ∀ x, 0 ≤ κ x) (hκm : ∫ x, κ x = 1) :
    let U := positiveNativeH1ChartValue s ρ a b ha hb c d χ hc hd u
    let Fj := fun j => positiveNativeCutoffForcingPartial
      s ρ a b ha hb c d χ η hc hd hηc hηd hK hKΩ j u f
    let dirs := fun j : Fin (Module.finrank ℝ E4) => EuclideanSpace.single j (1 : ℝ)
    ∀ j, Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ
        (IndexTheory.Index.FirstOrderGraphMollification.firstOrder pa pb dirs
          (IndexTheory.Index.L2ApproximateIdentity.mollify volume κ ε U))
        x (dirs j)) - ⇑(Fj j)) 2 volume) (𝓝[>] 0) (𝓝 0) :=
  (positiveNativeCutoff_mollifier_limits s ρ a b ha hb c d χ η
    hc hd hηc hηd hη hK hKΩ hχK u f hD hκ hκc hκn hκm).2.2.2

local notation "na" => (fun j : Fin (Module.finrank ℝ E4) =>
  extendedNegativeCoefficient Aₛ s.metric qₛ c d hK hKΩ (some j))
local notation "nb" => extendedNegativeCoefficient Aₛ s.metric qₛ c d hK hKΩ none

include hη hχK in
example (u : H₋) (f : H₊)
    (hD : negativeNativeH1Dirac s ρ a b ha hb u = inclusion I s.metric ρ a b ha hb f)
    {κ : EuStd → ℝ} (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ)
    (hκn : ∀ x, 0 ≤ κ x) (hκm : ∫ x, κ x = 1) :
    let U := negativeNativeH1ChartValue s ρ a b ha hb c d χ hc hd u
    let Fj := fun j => negativeNativeCutoffForcingPartial
      s ρ a b ha hb c d χ η hc hd hηc hηd hK hKΩ j u f
    let dirs := fun j : Fin (Module.finrank ℝ E4) => EuclideanSpace.single j (1 : ℝ)
    ∀ j, Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ
        (IndexTheory.Index.FirstOrderGraphMollification.firstOrder na nb dirs
          (IndexTheory.Index.L2ApproximateIdentity.mollify volume κ ε U))
        x (dirs j)) - ⇑(Fj j)) 2 volume) (𝓝[>] 0) (𝓝 0) :=
  (negativeNativeCutoff_mollifier_limits s ρ a b ha hb c d χ η
    hc hd hηc hηd hη hK hKΩ hχK u f hD hκ hκc hκn hκm).2.2.2

end Smoothability.SpinSpinCCompatibility
