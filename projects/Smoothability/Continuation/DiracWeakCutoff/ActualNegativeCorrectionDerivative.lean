import Continuation.DiracWeakCutoff.ChiralSmoothEquation
import Continuation.DiracWeakCutoff.WeakProduct
import Continuation.DiracH1CutoffJets.ActualCutoffJets

/-! Actual first weak partial of the negative cutoff correction on original H1. -/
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
private local instance correctionBorel : MeasurableSpace M := borel M
private local instance correctionBorelSpace : BorelSpace M := ⟨rfl⟩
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

/-- The actual first derivative of the correction is the sum of the two produced L2 multipliers.
It acts on the unchanged original negative H1 space. -/
def negativeNativeCorrectionDerivative (i : Fin (Module.finrank ℝ E4)) :
    H₋ →L[ℝ] Lp Spin4.positiveSpinors 2 (volume : Measure EuStd) :=
  (compactCoefficientPartialLp Bχ hBχ hBχc i).comp ((Qη).restrictScalars ℝ) +
    (Pχ).comp ((Tη i).restrictScalars ℝ)

/-- The named derivative is exactly the derivative-coefficient term plus the coefficient-partial
term, as an equality of actual Lp classes. -/
theorem negativeNativeCorrectionDerivative_apply
    (i : Fin (Module.finrank ℝ E4)) (u : H₋) :
    negativeNativeCorrectionDerivative s ρ a b ha hb c d χ η hηc hηd hK hKΩ i u =
      compactCoefficientPartialLp Bχ hBχ hBχc i (Qη u) + Pχ (Tη i u) := rfl

/-- On the original smooth image this is the genuine smooth coordinate value and first partial.
Their exact toLp classes are those in the original chart producers. -/
theorem negativeNativeCorrectionDerivative_smooth
    (i : Fin (Module.finrank ℝ E4)) (ψ : Spin4.NegativeSmoothL2 Cₛ s.metric) :
    negativeNativeCorrectionDerivative s ρ a b ha hb c d χ η hηc hηd hK hKΩ i
      (smoothEmbeddingH1 I s.metric ρ a b ha hb ψ) =
        compactCoefficientPartialLp Bχ hBχ hBχc i
          (smoothChartL2 I s.metric c d η.contMDiff hηc hηd ψ) +
        Pχ (derivativeL2Linear I c d η.contMDiff hηc hηd (EuclideanSpace.single i 1)
          (toSection I _ ψ)) :=
  congrArg₂ (fun U V => compactCoefficientPartialLp Bχ hBχ hBχc i U + Pχ V)
    (negativeNativeH1ChartValue_smooth s ρ a b ha hb c d η hηc hηd ψ)
    (negativeNativeH1ChartDerivative_smooth s ρ a b ha hb c d η hηc hηd i ψ)

/-- The actual correction has this genuine first weak partial. The input is arbitrary original
H1; the same dense smooth sequence supplies the value and derivative limits. -/
theorem negativeNativeCorrection_hasWeakPartialDeriv
    (i : Fin (Module.finrank ℝ E4)) (u : H₋) :
    ∀ L : Spin4.positiveSpinors →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (negativeNativeCorrectionDerivative
        s ρ a b ha hb c d χ η hηc hηd hK hKΩ i u x))
      (fun x => L (Pχ (Qη u) x)) Set.univ := by
  exact weak_partial_compact_coefficient_of_dense_extensions
    (S := Spin4.NegativeSmoothL2 Cₛ s.metric) (X := H₋)
    (V := Spin4.negativeSpinors) (W := Spin4.positiveSpinors)
    (d := Module.finrank ℝ E4)
    (smoothEmbeddingH1 (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb)
    (denseRange_smoothEmbeddingH1 I s.metric ρ a b ha hb)
    (fun ψ => chartCoordinatesLinear I c d η (toSection I _ ψ))
    (fun ψ =>
      (chartCoordinates_contDiff I c d η.contMDiff hηc hηd (toSection I _ ψ)).of_le
        (by simp))
    (fun ψ => chartCoordinates_memLp I c d η.contMDiff hηc hηd (toSection I _ ψ)) i
    (fun ψ => chartCoordinates_fderiv_memLp I c d η.contMDiff hηc hηd
      (toSection I _ ψ) (EuclideanSpace.single i 1))
    ((Qη).restrictScalars ℝ) ((Tη i).restrictScalars ℝ)
    (fun ψ => negativeNativeH1ChartValue_smooth s ρ a b ha hb c d η hηc hηd ψ)
    (fun ψ => negativeNativeH1ChartDerivative_smooth s ρ a b ha hb c d η hηc hηd i ψ)
    Bχ hBχ hBχc u

/-- The named derivative has the literal coefficient product-rule values almost everywhere. -/
theorem negativeNativeCorrectionDerivative_apply_ae
    (i : Fin (Module.finrank ℝ E4)) (u : H₋) :
    negativeNativeCorrectionDerivative s ρ a b ha hb c d χ η hηc hηd hK hKΩ i u =ᵐ[volume]
      fun x => (fderiv ℝ Bχ x (EuclideanSpace.single i 1)) (Qη u x) +
        Bχ x (Tη i u x) :=
  compactCoefficientProductPartialLp_apply_ae Bχ hBχ hBχc i (Qη u) (Tη i u)

end Smoothability.SpinSpinCCompatibility
