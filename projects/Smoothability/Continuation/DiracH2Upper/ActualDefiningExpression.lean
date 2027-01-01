import Continuation.DiracH2Upper.UniformExpression
import Continuation.DiracH2Completion.H2CoordinateBounds
import Continuation.DiracFirstJetImage.PositiveCoefficients
import Continuation.DiracNegativeFirstJetImage.NegativeCoefficients
import Continuation.DiracSmoothH2.ActualSmoothH2Bound

/-! Actual defining-partition Euclidean expressions controlled by original H2.
These are new receiving proofs; no arbitrary-cutoff H2 equivalence is used. -/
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


/-- Each original defining-partition coordinate expression and every first
output derivative are bounded by the literal original H2 norm. -/
theorem exists_positiveDefiningExpression_H2_bound (j : J)
    {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ chartCoefficientDomain (C := Cₛ) (a j) (b j)) :
    let ac := fun k => extendedPositiveCoefficient Aₛ s.metric qₛ (a j) (b j) hK hKΩ (some k)
    let bc := extendedPositiveCoefficient Aₛ s.metric qₛ (a j) (b j) hK hKΩ none
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ψ : Spin4.PositiveSmoothL2 Cₛ s.metric,
      (eLpNorm (P₀ ac bc (fun k => EuclideanSpace.single k 1)
        (chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ ψ))) 2 volume).toReal ≤
        B * ‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ‖ ∧
      ∀ i, (eLpNorm (fun y => fderiv ℝ
        (P₀ ac bc (fun k => EuclideanSpace.single k 1)
          (chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ ψ))) y
        (EuclideanSpace.single i 1)) 2 volume).toReal ≤
        B * ‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ‖ := by
  dsimp only
  exact EuclideanH2Upper.exists_firstOrder_toReal_bound
    (S := Spin4.PositiveSmoothL2 Cₛ s.metric)
    (V := Spin4.positiveSpinors) (W := Spin4.negativeSpinors)
    (d := Module.finrank ℝ E4)
    (fun k => extendedPositiveCoefficient Aₛ s.metric qₛ (a j) (b j) hK hKΩ (some k))
    (extendedPositiveCoefficient Aₛ s.metric qₛ (a j) (b j) hK hKΩ none)
    (fun k => (extendedPositiveCoefficient_properties Aₛ s.metric qₛ Rₛ
      (a j) (b j) hK hKΩ (some k)).1)
    (fun k => (extendedPositiveCoefficient_properties Aₛ s.metric qₛ Rₛ
      (a j) (b j) hK hKΩ (some k)).2.1)
    (extendedPositiveCoefficient_properties Aₛ s.metric qₛ Rₛ (a j) (b j) hK hKΩ none).1
    (extendedPositiveCoefficient_properties Aₛ s.metric qₛ Rₛ (a j) (b j) hK hKΩ none).2.1
    (fun ψ => chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ ψ))
    (fun ψ => chartCoordinates_contDiff I (a j) (b j) (ρ j).contMDiff
      (ha j) (hb j) (toSection I _ ψ))
    (fun ψ => chartCoordinates_memLp I (a j) (b j) (ρ j).contMDiff
      (ha j) (hb j) (toSection I _ ψ))
    (fun ψ i => chartCoordinates_fderiv_memLp I (a j) (b j) (ρ j).contMDiff
      (ha j) (hb j) (toSection I _ ψ) (EuclideanSpace.single i 1))
    (fun ψ i k => HermitianSectionH2.secondDerivativeCoordinates_memLp
      I (a j) (b j) (ρ j).contMDiff (ha j) (hb j) (toSection I _ ψ)
      (EuclideanSpace.single k 1) (EuclideanSpace.single i 1))
    (fun ψ => ‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ‖)
    (Q := 1 + (Module.finrank ℝ E4 : ℝ) + (Module.finrank ℝ E4 : ℝ)^2)
    (by positivity) (fun ψ => H2JetNorm.defining_jet_sum_le_H2 I s.metric ρ a b ha hb ψ j)

/-- Each original defining-partition coordinate expression and every first
output derivative are bounded by the literal original H2 norm. -/
theorem exists_negativeDefiningExpression_H2_bound (j : J)
    {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ chartCoefficientDomain (C := Cₛ) (a j) (b j)) :
    let ac := fun k => extendedNegativeCoefficient Aₛ s.metric qₛ (a j) (b j) hK hKΩ (some k)
    let bc := extendedNegativeCoefficient Aₛ s.metric qₛ (a j) (b j) hK hKΩ none
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ψ : Spin4.NegativeSmoothL2 Cₛ s.metric,
      (eLpNorm (P₀ ac bc (fun k => EuclideanSpace.single k 1)
        (chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ ψ))) 2 volume).toReal ≤
        B * ‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ‖ ∧
      ∀ i, (eLpNorm (fun y => fderiv ℝ
        (P₀ ac bc (fun k => EuclideanSpace.single k 1)
          (chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ ψ))) y
        (EuclideanSpace.single i 1)) 2 volume).toReal ≤
        B * ‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ‖ := by
  dsimp only
  exact EuclideanH2Upper.exists_firstOrder_toReal_bound
    (S := Spin4.NegativeSmoothL2 Cₛ s.metric)
    (V := Spin4.negativeSpinors) (W := Spin4.positiveSpinors)
    (d := Module.finrank ℝ E4)
    (fun k => extendedNegativeCoefficient Aₛ s.metric qₛ (a j) (b j) hK hKΩ (some k))
    (extendedNegativeCoefficient Aₛ s.metric qₛ (a j) (b j) hK hKΩ none)
    (fun k => (extendedNegativeCoefficient_properties Aₛ s.metric qₛ Rₛ
      (a j) (b j) hK hKΩ (some k)).1)
    (fun k => (extendedNegativeCoefficient_properties Aₛ s.metric qₛ Rₛ
      (a j) (b j) hK hKΩ (some k)).2.1)
    (extendedNegativeCoefficient_properties Aₛ s.metric qₛ Rₛ (a j) (b j) hK hKΩ none).1
    (extendedNegativeCoefficient_properties Aₛ s.metric qₛ Rₛ (a j) (b j) hK hKΩ none).2.1
    (fun ψ => chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ ψ))
    (fun ψ => chartCoordinates_contDiff I (a j) (b j) (ρ j).contMDiff
      (ha j) (hb j) (toSection I _ ψ))
    (fun ψ => chartCoordinates_memLp I (a j) (b j) (ρ j).contMDiff
      (ha j) (hb j) (toSection I _ ψ))
    (fun ψ i => chartCoordinates_fderiv_memLp I (a j) (b j) (ρ j).contMDiff
      (ha j) (hb j) (toSection I _ ψ) (EuclideanSpace.single i 1))
    (fun ψ i k => HermitianSectionH2.secondDerivativeCoordinates_memLp
      I (a j) (b j) (ρ j).contMDiff (ha j) (hb j) (toSection I _ ψ)
      (EuclideanSpace.single k 1) (EuclideanSpace.single i 1))
    (fun ψ => ‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ‖)
    (Q := 1 + (Module.finrank ℝ E4 : ℝ) + (Module.finrank ℝ E4 : ℝ)^2)
    (by positivity) (fun ψ => H2JetNorm.defining_jet_sum_le_H2 I s.metric ρ a b ha hb ψ j)

end Smoothability.SpinSpinCCompatibility
