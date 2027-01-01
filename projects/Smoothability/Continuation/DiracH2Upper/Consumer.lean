import Continuation.DiracH2Upper.All
import Continuation.DiracH2Upper.UpperCorrection

/-! Actual positive and negative defining-coordinate first-order upper bounds,
with no additional analytic bound hypothesis. -/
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
private local instance h2UpperConsumerBorel : MeasurableSpace M := borel M
private local instance h2UpperConsumerBorelSpace : BorelSpace M := ⟨rfl⟩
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
local notation "D₋" => Spin4.WeakDirac4.negativeTestOperator Aₛ s.metric qₛ hmₛ Rₛ


example (j : J)
    {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ chartCoefficientDomain (C := Cₛ) (a j) (b j)) :
    let ac := fun k => extendedPositiveCoefficient Aₛ s.metric qₛ (a j) (b j) hK hKΩ (some k)
    let bc := extendedPositiveCoefficient Aₛ s.metric qₛ (a j) (b j) hK hKΩ none
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ψ : Spin4.PositiveSmoothL2 Cₛ s.metric,
      (eLpNorm (IndexTheory.Index.FirstOrderGraphMollification.firstOrder
          ac bc (fun k => EuclideanSpace.single k 1)
        (chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ ψ))) 2 volume).toReal ≤
        B * ‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ‖ ∧
      ∀ i, (eLpNorm (fun y => fderiv ℝ
        (IndexTheory.Index.FirstOrderGraphMollification.firstOrder
          ac bc (fun k => EuclideanSpace.single k 1)
          (chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ ψ))) y
        (EuclideanSpace.single i 1)) 2 volume).toReal ≤
        B * ‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ‖ :=
  exists_positiveDefiningExpression_H2_bound s ρ a b ha hb j hK hKΩ

example (j : J)
    {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ chartCoefficientDomain (C := Cₛ) (a j) (b j)) :
    let ac := fun k => extendedNegativeCoefficient Aₛ s.metric qₛ (a j) (b j) hK hKΩ (some k)
    let bc := extendedNegativeCoefficient Aₛ s.metric qₛ (a j) (b j) hK hKΩ none
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ψ : Spin4.NegativeSmoothL2 Cₛ s.metric,
      (eLpNorm (IndexTheory.Index.FirstOrderGraphMollification.firstOrder
          ac bc (fun k => EuclideanSpace.single k 1)
        (chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ ψ))) 2 volume).toReal ≤
        B * ‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ‖ ∧
      ∀ i, (eLpNorm (fun y => fderiv ℝ
        (IndexTheory.Index.FirstOrderGraphMollification.firstOrder
          ac bc (fun k => EuclideanSpace.single k 1)
          (chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ ψ))) y
        (EuclideanSpace.single i 1)) 2 volume).toReal ≤
        B * ‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ‖ :=
  exists_negativeDefiningExpression_H2_bound s ρ a b ha hb j hK hKΩ

end Smoothability.SpinSpinCCompatibility
