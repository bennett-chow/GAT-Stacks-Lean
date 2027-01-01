import Continuation.DiracH3Completion.All
import Continuation.DiracH2CutoffJets.All

/-! Actual chiral consumers of the literal third-coordinate completion. -/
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
private local instance h2CompletionConsumerBorel : MeasurableSpace M := borel M
private local instance h2CompletionConsumerBorelSpace : BorelSpace M := ⟨rfl⟩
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
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)
local notation "Aₛ" => spinCConnectionForms s.smoothFrameLiftCover
local notation "qₛ" => metricCoframe s.smoothFrameLiftCover
local notation "hmₛ" => spinCCocycle_matchesCoframes s.smoothFrameLiftCover
local notation "Rₛ" => spinCFrameRegularity s.smoothFrameLiftCover
local notation "D₊" => Spin4.WeakDirac4.positiveTestOperator Aₛ s.metric qₛ hmₛ Rₛ
local notation "D₋" => Spin4.WeakDirac4.negativeTestOperator Aₛ s.metric qₛ hmₛ Rₛ


example : (HermitianSectionH3.h3Submodule (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb : Set (HermitianSectionH3.GraphAmbient
        (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb)) =
      closure (Set.range (HermitianSectionH3.graphMap (F := Spin4.positiveSpinors) (V := V₊)
        I s.metric ρ a b ha hb)) := rfl

example (ψ : Spin4.PositiveSmoothL2 Cₛ s.metric) :
    HermitianSectionH3.toH1
      (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb
      (HermitianSectionH3.smoothEmbeddingH3
      (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb ψ) =
        HermitianSectionH1.smoothEmbeddingH1
      (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb ψ :=
  HermitianSectionH3.toH1_smoothEmbedding
      (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb ψ

example (z : HermitianSectionH3.H3 (F := Spin4.positiveSpinors) (V := V₊)
    I s.metric ρ a b ha hb) (j : J) (i k l : Fin (Module.finrank ℝ E4)) :
    ∀ L : Spin4.positiveSpinors →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv l
      (fun y => L (HermitianSectionH3.thirdJetCoordinate
        (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb j i k l z y))
      (fun y => L (positiveNativeH2ChartSecondDerivative s ρ a b ha hb
        (a j) (b j) (ρ j) (ha j) (hb j) i k
        (HermitianSectionH3.toH2
      (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb z) y)) Set.univ := by
  simpa only [positiveNativeH2ChartSecondDerivative_defining] using
    HermitianSectionH3.thirdJetCoordinate_hasWeakPartialDeriv
      (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb z j i k l

example : Function.Injective (HermitianSectionH3.inclusion (F := Spin4.positiveSpinors)
      (V := V₊) I s.metric ρ a b ha hb) :=
  positiveDonorH3Inclusion_injective s ρ a b ha hb

example : (HermitianSectionH3.h3Submodule (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb : Set (HermitianSectionH3.GraphAmbient
        (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb)) =
      closure (Set.range (HermitianSectionH3.graphMap (F := Spin4.negativeSpinors) (V := V₋)
        I s.metric ρ a b ha hb)) := rfl

example (ψ : Spin4.NegativeSmoothL2 Cₛ s.metric) :
    HermitianSectionH3.toH1
      (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb
      (HermitianSectionH3.smoothEmbeddingH3
      (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb ψ) =
        HermitianSectionH1.smoothEmbeddingH1
      (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb ψ :=
  HermitianSectionH3.toH1_smoothEmbedding
      (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb ψ

example (z : HermitianSectionH3.H3 (F := Spin4.negativeSpinors) (V := V₋)
    I s.metric ρ a b ha hb) (j : J) (i k l : Fin (Module.finrank ℝ E4)) :
    ∀ L : Spin4.negativeSpinors →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv l
      (fun y => L (HermitianSectionH3.thirdJetCoordinate
        (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb j i k l z y))
      (fun y => L (negativeNativeH2ChartSecondDerivative s ρ a b ha hb
        (a j) (b j) (ρ j) (ha j) (hb j) i k
        (HermitianSectionH3.toH2
      (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb z) y)) Set.univ := by
  simpa only [negativeNativeH2ChartSecondDerivative_defining] using
    HermitianSectionH3.thirdJetCoordinate_hasWeakPartialDeriv
      (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb z j i k l

example : Function.Injective (HermitianSectionH3.inclusion (F := Spin4.negativeSpinors)
      (V := V₋) I s.metric ρ a b ha hb) :=
  negativeDonorH3Inclusion_injective s ρ a b ha hb

end Smoothability.SpinSpinCCompatibility
