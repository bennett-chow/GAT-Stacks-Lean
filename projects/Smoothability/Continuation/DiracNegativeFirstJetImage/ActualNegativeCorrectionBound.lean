import Continuation.DiracFirstJetImage.UniformCorrection
import Continuation.DiracFirstJetImage.UniformImageBound
import Continuation.DiracNegativeFirstJetImage.NegativeCutoffOutput
import Continuation.DiracNegativeFirstJetImage.CutoffSymbolExtensionNegative
import Continuation.DiracFirstJetImage.ActualNegativeValueBound
import Continuation.DiracFirstJetImage.ActualNegativeDerivativeValueBound
import Continuation.DiracFirstJetImage.ActualPositiveDerivativeValueBound

/-! The actual extended operator derivative is controlled by the original
section and its original smooth Dirac image, with no cutoff output assumption. -/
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
private local instance actualCutoffBorel : MeasurableSpace M := borel M
private local instance actualCutoffBorelSpace : BorelSpace M := ⟨rfl⟩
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

/-- Actual compact cutoff-symbol differentiation removes D(χψ) from the bound.
The only Sobolev norms are the original H1 norm of ψ and of its actual D− image. -/
theorem exists_negativeExtendedDerivative_H1_bound
    (c d : M) (χ η : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)
    (hηc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source)
    (hηd : tsupport (η : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)
    (hη : ∀ᶠ x in 𝓝ˢ (tsupport (χ : M → ℝ)), η x = 1)
    {K : Set EuStd} (hK : IsCompact K) (hKΩ : K ⊆ chartCoefficientDomain (C := Cₛ) c d)
    (hχK : (fun x => toEuclidean (extChartAt I c x)) '' tsupport (χ : M → ℝ) ⊆ K)
    (v : EuStd) (hv : ‖v‖ ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ψ : Spin4.NegativeSmoothL2 Cₛ s.metric,
      (eLpNorm (fun y => fderiv ℝ
        (IndexTheory.Index.FirstOrderGraphMollification.firstOrder
          (fun j => extendedNegativeCoefficient Aₛ s.metric qₛ c d hK hKΩ (some j))
          (extendedNegativeCoefficient Aₛ s.metric qₛ c d hK hKΩ none)
          (fun j => EuclideanSpace.single j 1)
          (chartCoordinatesLinear I c d χ (toSection I _ ψ))) y v) 2 volume).toReal ≤
        B * (‖smoothEmbeddingH1 I s.metric ρ a b ha hb ψ‖ +
          ‖smoothEmbeddingH1 I s.metric ρ a b ha hb (D₋ ψ)‖) := by
  apply Smoothability.DiracFirstJetImage.exists_derivative_correction_bound
    (negativeExtended (C := Cₛ) s.metric qₛ χ c d hK hKΩ)
    (negativeExtended_properties Aₛ s.metric qₛ Rₛ χ c d hK hKΩ).1
    (negativeExtended_properties Aₛ s.metric qₛ Rₛ χ c d hK hKΩ).2.1 v
    (fun ψ => chartCoordinatesLinear I c d η (toSection I _ ψ))
    (fun ψ => chartCoordinatesLinear I c d χ (toSection I _ (D₋ ψ)))
  · exact fun ψ => chartCoordinates_contDiff I c d η.contMDiff hηc hηd (toSection I _ ψ)
  · exact fun ψ => chartCoordinates_hasCompactSupport I c d hηc (toSection I _ ψ)
  · exact fun ψ => chartCoordinates_contDiff I c d χ.contMDiff hc hd (toSection I _ (D₋ ψ))
  · exact fun ψ => chartCoordinates_hasCompactSupport I c d hc (toSection I _ (D₋ ψ))
  · intro ψ
    exact (negative_cutoff_extended_coordinates_toSection Aₛ s.metric qₛ hmₛ Rₛ
      c d χ hc hd hK hKΩ hχK η hη.self_of_nhdsSet ψ).symm.trans
        (negativeCutoff_coordinates_extended Aₛ s.metric qₛ hmₛ Rₛ c d χ hd hK hKΩ
          hχK η hη (toSection I _ ψ))
  · exact fun _ => norm_nonneg _
  · exact fun _ => norm_nonneg _
  · exact exists_negativeArbitraryCutoffValue_H1_bound s ρ a b ha hb c d η hηc hηd
  · exact exists_negativeArbitraryCutoffDerivative_eLpNorm_H1_bound
      s ρ a b ha hb c d η hηc hηd v hv
  · exact Smoothability.DiracFirstJetImage.exists_bound_comp
      (fun ψ => (eLpNorm (fun y => fderiv ℝ
        (chartCoordinatesLinear I c d χ (toSection I _ ψ)) y v) 2 volume).toReal)
      (fun ψ => ‖smoothEmbeddingH1 I s.metric ρ a b ha hb ψ‖)
      (exists_positiveArbitraryCutoffDerivative_eLpNorm_H1_bound
        s ρ a b ha hb c d χ hc hd v hv) D₋
end Smoothability.SpinSpinCCompatibility
