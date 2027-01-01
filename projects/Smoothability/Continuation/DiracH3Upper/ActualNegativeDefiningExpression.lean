import Continuation.DiracH3Upper.HermitianExpression
import Continuation.DiracH3Upper.H3JetNorm
import Continuation.DiracH2Upper.ActualDefiningExpression

/-! Original native defining expressions with all actual input jets through order three. -/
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
local notation "P₀" => IndexTheory.Index.FirstOrderGraphMollification.firstOrder
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] (s : TangentSpinLift I M)
private local instance h2UpperBorel : MeasurableSpace M := borel M
private local instance h2UpperBorelSpace : BorelSpace M := ⟨rfl⟩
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


local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)

/-- Every ordered second derivative of the actual defining-partition expression
is bounded by the original H3 norm, with one constant before the section and indices. -/
theorem exists_negativeDefiningExpression_second_H3_bound (j : J)
    {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ chartCoefficientDomain (C := Cₛ) (a j) (b j)) :
    let ac := fun k => extendedNegativeCoefficient Aₛ s.metric qₛ (a j) (b j) hK hKΩ (some k)
    let bc := extendedNegativeCoefficient Aₛ s.metric qₛ (a j) (b j) hK hKΩ none
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ψ : Spin4.NegativeSmoothL2 Cₛ s.metric, ∀ i k,
      (eLpNorm (fun y => fderiv ℝ (fun z => fderiv ℝ
        (P₀ ac bc (fun l => EuclideanSpace.single l 1)
          (chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ ψ))) z
        (EuclideanSpace.single i 1)) y (EuclideanSpace.single k 1)) 2 volume).toReal ≤
        B * ‖HermitianSectionH3.smoothEmbeddingH3
          (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb ψ‖ := by
  dsimp only
  exact H3JetNorm.exists_defining_second_output_bound
    (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb j
    (fun k => extendedNegativeCoefficient Aₛ s.metric qₛ (a j) (b j) hK hKΩ (some k))
    (extendedNegativeCoefficient Aₛ s.metric qₛ (a j) (b j) hK hKΩ none)
    (fun k => (extendedNegativeCoefficient_properties Aₛ s.metric qₛ Rₛ
      (a j) (b j) hK hKΩ (some k)).1)
    (fun k => (extendedNegativeCoefficient_properties Aₛ s.metric qₛ Rₛ
      (a j) (b j) hK hKΩ (some k)).2.1)
    (extendedNegativeCoefficient_properties Aₛ s.metric qₛ Rₛ (a j) (b j) hK hKΩ none).1
    (extendedNegativeCoefficient_properties Aₛ s.metric qₛ Rₛ (a j) (b j) hK hKΩ none).2.1

end Smoothability.SpinSpinCCompatibility
