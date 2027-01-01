import Continuation.DiracWeakCutoff.ActualPositiveForcing
import Continuation.DiracWeakCutoff.ChiralGraphMollifier
import Continuation.DiracL2Cutoff.All
import Continuation.DiracFirstJetImage.ActualCorrectionBound
import Continuation.SpinCCompatibility.NativeTestCompatibility

/-! Four simultaneous graph limits from an actual original H1 Dirac pair. -/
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
/-- A genuine original H1 Dirac pair produces the four limits for one fixed mollifier.
All weak equations and first partials are proved by the receiving geometric producers. -/
theorem positiveNativeCutoff_mollifier_limits (u : H₊) (f : H₋)
    (hD : positiveNativeH1Dirac s ρ a b ha hb u = inclusion I s.metric ρ a b ha hb f)
    {κ : EuStd → ℝ} (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ)
    (hκn : ∀ x, 0 ≤ κ x) (hκm : ∫ x, κ x = 1) :
    let U := positiveNativeH1ChartValue s ρ a b ha hb c d χ hc hd u
    let Uj := fun j => positiveNativeH1ChartDerivative s ρ a b ha hb c d χ hc hd j u
    let F := positiveNativeCutoffForcing s ρ a b ha hb c d χ η hc hd hηc hηd hK hKΩ u f
    let Fj := fun j => positiveNativeCutoffForcingPartial
      s ρ a b ha hb c d χ η hc hd hηc hηd hK hKΩ j u f
    let dirs := fun j : Fin (Module.finrank ℝ E4) => EuclideanSpace.single j (1 : ℝ)
    let v := fun ε => IndexTheory.Index.L2ApproximateIdentity.mollify volume κ ε U
    Tendsto (fun ε : ℝ => eLpNorm (v ε - ⇑U) 2 volume) (𝓝[>] 0) (𝓝 0) ∧
    (∀ j, Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ (v ε) x (dirs j)) - ⇑(Uj j)) 2 volume) (𝓝[>] 0) (𝓝 0)) ∧
    Tendsto (fun ε : ℝ => eLpNorm
      (IndexTheory.Index.FirstOrderGraphMollification.firstOrder pa pb dirs (v ε) - ⇑F)
      2 volume) (𝓝[>] 0) (𝓝 0) ∧
    (∀ j, Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ
        (IndexTheory.Index.FirstOrderGraphMollification.firstOrder pa pb dirs (v ε))
        x (dirs j)) - ⇑(Fj j)) 2 volume) (𝓝[>] 0) (𝓝 0)) :=
  positiveFirstJetLp_mollifier_limits Aₛ s.metric qₛ Rₛ c d hK hKΩ
    (positiveNativeH1ChartValue s ρ a b ha hb c d χ hc hd u)
    (fun j => positiveNativeH1ChartDerivative s ρ a b ha hb c d χ hc hd j u)
    (positiveNativeCutoffForcing s ρ a b ha hb c d χ η hc hd hηc hηd hK hKΩ u f)
    (fun j => positiveNativeCutoffForcingPartial
      s ρ a b ha hb c d χ η hc hd hηc hηd hK hKΩ j u f)
    (fun j => positiveNativeH1ChartDerivative_hasWeakPartialDeriv
      s ρ a b ha hb c d χ hc hd j u)
    (fun j => positiveNativeCutoffForcing_hasWeakPartialDeriv
      s ρ a b ha hb c d χ η hc hd hηc hηd hK hKΩ j u f)
    (positiveNativeCutoffForcing_weakEquation
      s ρ a b ha hb c d χ η hc hd hηc hηd hη hK hKΩ hχK u f hD)
    hκ hκc hκn hκm

end Smoothability.SpinSpinCCompatibility
