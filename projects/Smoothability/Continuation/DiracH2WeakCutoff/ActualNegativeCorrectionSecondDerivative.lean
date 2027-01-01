import Continuation.DiracH2WeakCutoff.SecondWeakProduct
import Continuation.DiracH2CutoffJets.ActualCutoffSecondWeak
import Continuation.DiracWeakCutoff.ActualNegativeCorrectionDerivative

/-! Ordered second weak partials of the actual negative cutoff correction.
The bounded maps act on the original H2 and retain the original compact coefficient. -/
noncomputable section
open Bundle Set Filter MeasureTheory IndexTheory.Index
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology IndexTheory.Index.ComplexSmoothSections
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
private local instance secondCorrectionBorel : MeasurableSpace M := borel M
private local instance secondCorrectionBorelSpace : BorelSpace M := ⟨rfl⟩
open HermitianSectionL2 HermitianSectionH1 HermitianSectionChartL2
open Spin4.ChartCoefficients4 Spin4.CutoffSymbol4 Spin4.CompletedCutoff4
open Smoothability.DiracWeakCutoff
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ s.smoothFrameLiftCover.cover (b j))
attribute [local instance] negativeEnergyH1Inner negativeEnergyL2Inner
  negativeEnergyTargetInner negativeEnergyH1Complete
  positiveEnergyH1Inner positiveEnergyL2Inner positiveEnergyTargetInner positiveEnergyH1Complete
local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "Aₛ" => spinCConnectionForms s.smoothFrameLiftCover
local notation "qₛ" => metricCoframe s.smoothFrameLiftCover
local notation "Rₛ" => spinCFrameRegularity s.smoothFrameLiftCover
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)
local notation "H₋" => HermitianSectionH1.H1 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "Z₋" => HermitianSectionH2.H2 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
private local instance nativeH2NormedSpace : NormedSpace ℂ Z₋ :=
  Submodule.normedSpace (𝕜 := ℂ)
    (HermitianSectionH2.h2Submodule (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb)
variable (c d : M) (χ η : C^∞⟮I, M; ℝ⟯)
  (hηc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source)
  (hηd : tsupport (η : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)
  {K : Set EuStd} (hK : IsCompact K)
  (hKΩ : K ⊆ chartCoefficientDomain
    (C := spinCCocycle s.smoothFrameLiftCover) c d)
local notation "Bχ" => negativeExtended (C := Cₛ) s.metric qₛ χ c d hK hKΩ
local notation "hBχ" => And.left (negativeExtended_properties Aₛ s.metric qₛ Rₛ χ c d hK hKΩ)
local notation "hBχc" =>
  And.left (And.right (negativeExtended_properties Aₛ s.metric qₛ Rₛ χ c d hK hKΩ))
local notation "Qη" => negativeNativeH1ChartValue s ρ a b ha hb c d η hηc hηd
local notation "Tη" => negativeNativeH1ChartDerivative s ρ a b ha hb c d η hηc hηd
local notation "Pχ" => negativeCorrectionLp Aₛ s.metric qₛ Rₛ c d hK hKΩ χ


local notation "Q₂" => ContinuousLinearMap.comp (Qη)
  (HermitianSectionH2.toH1 (F := Spin4.negativeSpinors) (V := V₋)
    I s.metric ρ a b ha hb)
local notation "T₂" => fun i => ContinuousLinearMap.comp (Tη i)
  (HermitianSectionH2.toH1 (F := Spin4.negativeSpinors) (V := V₋)
    I s.metric ρ a b ha hb)
local notation "S₂" => negativeNativeH2ChartSecondDerivative
  s ρ a b ha hb c d η hηc hηd

/-- The outer j derivative of the inner i cutoff correction, with all four product terms. -/
def negativeNativeH2CorrectionSecondDerivative
    (i j : Fin (Module.finrank ℝ E4)) (u : Z₋) :
    Lp Spin4.positiveSpinors 2 (volume : Measure EuStd) :=
  (compactCoefficientPartialLp (coefficientPartial Bχ i)
      (coefficientPartial_contDiff Bχ hBχ i)
      (coefficientPartial_hasCompactSupport Bχ hBχc i) j (Q₂ u) +
    compactCoefficientPartialLp Bχ hBχ hBχc i (T₂ j u)) +
  (compactCoefficientPartialLp Bχ hBχ hBχc j (T₂ i u) + Pχ (S₂ i j u))

/-- The second correction depends continuously on the original H2 input. -/
theorem continuous_negativeNativeH2CorrectionSecondDerivative
    (i j : Fin (Module.finrank ℝ E4)) :
    Continuous (negativeNativeH2CorrectionSecondDerivative
      s ρ a b ha hb c d χ η hηc hηd hK hKΩ i j) :=
  (((compactCoefficientPartialLp (coefficientPartial Bχ i)
      (coefficientPartial_contDiff Bχ hBχ i)
      (coefficientPartial_hasCompactSupport Bχ hBχc i) j).continuous.comp
        (Q₂).continuous).add
    ((compactCoefficientPartialLp Bχ hBχ hBχc i).continuous.comp (T₂ j).continuous)).add
  (((compactCoefficientPartialLp Bχ hBχ hBχc j).continuous.comp (T₂ i).continuous).add
    ((Pχ).continuous.comp (S₂ i j).continuous))

/-- The four actual L2 terms are the ordered weak derivative of the existing first partial.
The input is arbitrary original H2; neither a Dirac equation nor a third jet is assumed. -/
theorem negativeNativeH2CorrectionSecondDerivative_hasWeakPartialDeriv
    (i j : Fin (Module.finrank ℝ E4)) (u : Z₋) :
    ∀ L : Spin4.positiveSpinors →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (negativeNativeH2CorrectionSecondDerivative
        s ρ a b ha hb c d χ η hηc hηd hK hKΩ i j u x))
      (fun x => L (negativeNativeCorrectionDerivative
        s ρ a b ha hb c d χ η hηc hηd hK hKΩ i
        (HermitianSectionH2.toH1 I s.metric ρ a b ha hb u) x)) Set.univ :=
  (weak_second_partial_compact_coefficient_Lp i j (Q₂ u) (T₂ i u) (T₂ j u) (S₂ i j u)
    (negativeNativeH1ChartDerivative_hasWeakPartialDeriv s ρ a b ha hb c d η hηc hηd i
      (HermitianSectionH2.toH1 I s.metric ρ a b ha hb u))
    (negativeNativeH1ChartDerivative_hasWeakPartialDeriv s ρ a b ha hb c d η hηc hηd j
      (HermitianSectionH2.toH1 I s.metric ρ a b ha hb u))
    (negativeNativeH2ChartSecondDerivative_hasWeakPartialDeriv
      s ρ a b ha hb c d η hηc hηd i j u) Bχ hBχ hBχc).2

end Smoothability.SpinSpinCCompatibility
