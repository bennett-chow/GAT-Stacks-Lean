import Continuation.DiracH2WeakCutoff.ActualNegativeCorrectionSecondDerivative
import Continuation.DiracWeakCutoff.ActualNegativeForcing

/-! Produced ordered second weak partials of the original native cutoff forcing. -/
noncomputable section
open Bundle Set Filter MeasureTheory IndexTheory.Index
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology
namespace Smoothability.SpinSpinCCompatibility
attribute [local instance] energyResolventCompatibility_negative_norm
  energyResolventCompatibility_negative_inner energyResolventCompatibility_negative_real
  energyResolventCompatibility_positive_norm energyResolventCompatibility_positive_inner
  energyResolventCompatibility_positive_real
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
attribute [local instance] negativeEnergyH1Inner negativeEnergyL2Inner
  negativeEnergyTargetInner negativeEnergyH1Complete
  positiveEnergyH1Inner positiveEnergyL2Inner positiveEnergyTargetInner positiveEnergyH1Complete


open Spin4.ChartCoefficients4 Spin4.ChartCoefficientExtension4
open Spin4.FirstJetImage4 Spin4.CutoffSymbol4 FirstOrderGraphMollification
local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "Aₛ" => spinCConnectionForms s.smoothFrameLiftCover
local notation "qₛ" => metricCoframe s.smoothFrameLiftCover
local notation "hmₛ" => spinCCocycle_matchesCoframes s.smoothFrameLiftCover
local notation "Rₛ" => spinCFrameRegularity s.smoothFrameLiftCover
local notation "D₋" => Spin4.WeakDirac4.negativeTestOperator Aₛ s.metric qₛ hmₛ Rₛ

open Smoothability.DiracWeakCutoff Spin4.CompletedCutoff4
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "H₊" => HermitianSectionH1.H1 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "H₋" => HermitianSectionH1.H1 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "Z₋" => HermitianSectionH2.H2 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "Z₊" => HermitianSectionH2.H2
  (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb
variable (c d : M) (χ η : C^∞⟮I, M; ℝ⟯)
  (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
  (hd : tsupport (χ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)
  (hηc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source)
  (hηd : tsupport (η : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)
  {K : Set EuStd} (hK : IsCompact K)
  (hKΩ : K ⊆ chartCoefficientDomain
    (C := spinCCocycle s.smoothFrameLiftCover) c d)
local notation "pa" => (fun j : Fin (Module.finrank ℝ E4) =>
  extendedNegativeCoefficient Aₛ s.metric qₛ c d hK hKΩ (some j))
local notation "pb" => extendedNegativeCoefficient Aₛ s.metric qₛ c d hK hKΩ none
local notation "Bχ" => negativeExtended (C := Cₛ) s.metric qₛ χ c d hK hKΩ
local notation "hBχ" => And.left (negativeExtended_properties Aₛ s.metric qₛ Rₛ χ c d hK hKΩ)
local notation "hBχc" =>
  And.left (And.right (negativeExtended_properties Aₛ s.metric qₛ Rₛ χ c d hK hKΩ))


/-- The actual second forcing partial is the opposite input second coordinate plus the
four-term cutoff correction, retaining inner i then outer j. -/
def negativeNativeH2CutoffForcingSecondPartial
    (i j : Fin (Module.finrank ℝ E4)) (u : Z₋) (f : Z₊) :
    Lp Spin4.positiveSpinors 2 (volume : Measure EuStd) :=
  positiveNativeH2ChartSecondDerivative s ρ a b ha hb c d χ hc hd i j f +
    negativeNativeH2CorrectionSecondDerivative
      s ρ a b ha hb c d χ η hηc hηd hK hKΩ i j u

/-- Every ordered second forcing partial is genuine on arbitrary original H2 input pairs.
There is no graph-equation, third-derivative or graph-approximation premise. -/
theorem negativeNativeH2CutoffForcingSecondPartial_hasWeakPartialDeriv
    (i j : Fin (Module.finrank ℝ E4)) (u : Z₋) (f : Z₊) :
    ∀ L : Spin4.positiveSpinors →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (negativeNativeH2CutoffForcingSecondPartial
        s ρ a b ha hb c d χ η hc hd hηc hηd hK hKΩ i j u f x))
      (fun x => L (negativeNativeCutoffForcingPartial
        s ρ a b ha hb c d χ η hc hd hηc hηd hK hKΩ i
        (HermitianSectionH2.toH1 I s.metric ρ a b ha hb u)
        (HermitianSectionH2.toH1 I s.metric ρ a b ha hb f) x)) Set.univ :=
  weak_partial_add_Lp j
    (positiveNativeH2ChartSecondDerivative s ρ a b ha hb c d χ hc hd i j f)
    (positiveNativeH1ChartDerivative s ρ a b ha hb c d χ hc hd i
      (HermitianSectionH2.toH1 I s.metric ρ a b ha hb f))
    (negativeNativeH2CorrectionSecondDerivative
      s ρ a b ha hb c d χ η hηc hηd hK hKΩ i j u)
    (negativeNativeCorrectionDerivative s ρ a b ha hb c d χ η hηc hηd hK hKΩ i
      (HermitianSectionH2.toH1 I s.metric ρ a b ha hb u))
    (positiveNativeH2ChartSecondDerivative_hasWeakPartialDeriv
      s ρ a b ha hb c d χ hc hd i j f)
    (negativeNativeH2CorrectionSecondDerivative_hasWeakPartialDeriv
      s ρ a b ha hb c d χ η hηc hηd hK hKΩ i j u)

end Smoothability.SpinSpinCCompatibility
