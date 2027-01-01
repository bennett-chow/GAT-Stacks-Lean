import Continuation.DiracWeakCutoff.ChiralSmoothEquation
import Continuation.DiracL2Cutoff.All
import Continuation.DiracFirstJetImage.ActualCorrectionBound
import Continuation.SpinCCompatibility.NativeTestCompatibility

/-! Exact completed positive local cutoff equation, with its true commutator. -/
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

/-- The actual compactly extended positive operator applied to the completed
cutoff value and all its genuine first weak partials. -/
def positiveNativeCutoffExpression (u : H₊) :
    Lp Spin4.negativeSpinors 2 (volume : Measure EuStd) :=
  positiveFirstJetLp Aₛ s.metric qₛ Rₛ c d hK hKΩ
    (positiveNativeH1ChartValue s ρ a b ha hb c d χ hc hd u)
    (fun j => positiveNativeH1ChartDerivative s ρ a b ha hb c d χ hc hd j u)

/-- The finite first-order cutoff expression is continuous on the original H1. -/
theorem positiveNativeCutoffExpression_continuous :
    Continuous (positiveNativeCutoffExpression s ρ a b ha hb c d χ hc hd hK hKΩ) :=
  positiveFirstJetLp_continuous Aₛ s.metric qₛ Rₛ c d hK hKΩ
    (positiveNativeH1ChartValue s ρ a b ha hb c d χ hc hd)
    (fun j => positiveNativeH1ChartDerivative s ρ a b ha hb c d χ hc hd j)
    (positiveNativeH1ChartValue s ρ a b ha hb c d χ hc hd).continuous
    (fun j => (positiveNativeH1ChartDerivative s ρ a b ha hb c d χ hc hd j).continuous)

include hη hχK in
/-- The actual completed cutoff operator equals the localized original Dirac image
plus the actual cutoff commutator. The equality is proved on all of the original H1. -/
theorem positiveNativeCutoffExpression_eq (u : H₊) :
    positiveNativeCutoffExpression s ρ a b ha hb c d χ hc hd hK hKΩ u =
      negativeNativeL2ChartValue s c d χ hc hd (positiveNativeH1Dirac s ρ a b ha hb u) +
        positiveCorrectionLp Aₛ s.metric qₛ Rₛ c d hK hKΩ χ
          (positiveNativeH1ChartValue s ρ a b ha hb c d η hηc hηd u) := by
  apply isClosed_property (denseRange_smoothEmbeddingH1
    (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb)
    (isClosed_eq
      (positiveNativeCutoffExpression_continuous s ρ a b ha hb c d χ hc hd hK hKΩ)
      (((negativeNativeL2ChartValue s c d χ hc hd).continuous.comp
          (positiveNativeH1Dirac s ρ a b ha hb).continuous).add
        ((positiveCorrectionLp Aₛ s.metric qₛ Rₛ c d hK hKΩ χ).continuous.comp
          (positiveNativeH1ChartValue s ρ a b ha hb c d η hηc hηd).continuous)))
  intro ψ
  have hD := congrArg (negativeNativeL2ChartValue s c d χ hc hd)
    (positiveNativeH1Dirac_testOperator s ρ a b ha hb ψ)
  have hD' := hD.trans (negativeNativeL2ChartValue_smooth s c d χ hc hd (D₊ ψ))
  unfold positiveNativeCutoffExpression
  simp only [Pi.add_apply, Function.comp_apply, positiveNativeH1ChartValue_smooth,
    positiveNativeH1ChartDerivative_smooth, hD']
  exact positiveFirstJetLp_smoothChart Aₛ s.metric qₛ Rₛ hmₛ c d hK hKΩ χ η
    hc hd hηc hηd hη hχK ψ

include hη hχK in
/-- If the original Dirac image has an H1 representative, the cutoff equation
has exactly its H1-localized value plus the genuine cutoff commutator. -/
theorem positiveNativeCutoffExpression_eq_of_image (u : H₊) (f : H₋)
    (hD : positiveNativeH1Dirac s ρ a b ha hb u = inclusion I s.metric ρ a b ha hb f) :
    positiveNativeCutoffExpression s ρ a b ha hb c d χ hc hd hK hKΩ u =
      negativeNativeH1ChartValue s ρ a b ha hb c d χ hc hd f +
        positiveCorrectionLp Aₛ s.metric qₛ Rₛ c d hK hKΩ χ
          (positiveNativeH1ChartValue s ρ a b ha hb c d η hηc hηd u) := by
  have h := positiveNativeCutoffExpression_eq s ρ a b ha hb c d χ η
    hc hd hηc hηd hη hK hKΩ hχK u
  have hF := DFunLike.congr_fun
    (negativeNativeH1ChartValue_eq_L2_comp_inclusion s c d χ hc hd ρ a b ha hb) f
  exact h.trans (congrArg (fun v => v +
    positiveCorrectionLp Aₛ s.metric qₛ Rₛ c d hK hKΩ χ
      (positiveNativeH1ChartValue s ρ a b ha hb c d η hηc hηd u))
    ((congrArg (negativeNativeL2ChartValue s c d χ hc hd) hD).trans hF.symm))

include hη hχK in
/-- An actual H1 Dirac pair produces the whole-volume weak cutoff equation;
no distributional equation or graph-approximation premise is supplied. -/
theorem positiveNativeCutoff_weakEquation (u : H₊) (f : H₋)
    (hD : positiveNativeH1Dirac s ρ a b ha hb u = inclusion I s.metric ρ a b ha hb f) :
    IndexTheory.Index.FirstOrderGraphMollification.WeakEquation volume pa pb
      (fun j => EuclideanSpace.single j 1)
      (positiveNativeH1ChartValue s ρ a b ha hb c d χ hc hd u)
      ((negativeNativeH1ChartValue s ρ a b ha hb c d χ hc hd f +
        positiveCorrectionLp Aₛ s.metric qₛ Rₛ c d hK hKΩ χ
          (positiveNativeH1ChartValue s ρ a b ha hb c d η hηc hηd u)) :
        Lp Spin4.negativeSpinors 2 (volume : Measure EuStd)) :=
  positiveFirstJetLp_weakEquation_of_eq Aₛ s.metric qₛ Rₛ c d hK hKΩ
    (positiveNativeH1ChartValue s ρ a b ha hb c d χ hc hd u)
    (fun j => positiveNativeH1ChartDerivative s ρ a b ha hb c d χ hc hd j u)
    (negativeNativeH1ChartValue s ρ a b ha hb c d χ hc hd f +
      positiveCorrectionLp Aₛ s.metric qₛ Rₛ c d hK hKΩ χ
        (positiveNativeH1ChartValue s ρ a b ha hb c d η hηc hηd u))
    (fun j => positiveNativeH1ChartDerivative_hasWeakPartialDeriv
      s ρ a b ha hb c d χ hc hd j u)
    (positiveNativeCutoffExpression_eq_of_image s ρ a b ha hb c d χ η
      hc hd hηc hηd hη hK hKΩ hχK u f hD)

end Smoothability.SpinSpinCCompatibility
