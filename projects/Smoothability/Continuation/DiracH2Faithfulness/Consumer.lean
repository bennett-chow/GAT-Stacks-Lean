import Continuation.DiracH2Faithfulness.All
import Continuation.DiracSmoothH2.ActualSmoothH2Bound

/-! Faithful realization of both original chiral H2 completions in their original L2 spaces. -/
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


example : Function.Injective (HermitianSectionH2.toH1 (F := Spin4.positiveSpinors)
    (V := V₊) I s.metric ρ a b ha hb) :=
  HermitianSectionH2.toH1_injective I s.metric ρ a b ha hb

example : Function.Injective (HermitianSectionH2.inclusion (F := Spin4.positiveSpinors)
    (V := V₊) I s.metric ρ a b ha hb) :=
  positiveDonorH2Inclusion_injective s ρ a b ha hb

example : CompleteSpace (HermitianSectionH2.H2 (F := Spin4.positiveSpinors)
    (V := V₊) I s.metric ρ a b ha hb) :=
  HermitianSectionH2.h2Complete I s.metric ρ a b ha hb

example (ψ : Spin4.PositiveSmoothL2 Cₛ s.metric)
    (j : J) (i k : Fin (Module.finrank ℝ E4)) :
    HermitianSectionH2.secondJetCoordinate I s.metric ρ a b ha hb j i k
      (HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ) =
      HermitianSectionH2.secondDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff
        (ha j) (hb j) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
        (toSection I _ ψ) :=
  HermitianSectionH2.secondJetCoordinate_smoothEmbedding I s.metric ρ a b ha hb ψ j i k

example : Function.Injective (HermitianSectionH2.toH1 (F := Spin4.negativeSpinors)
    (V := V₋) I s.metric ρ a b ha hb) :=
  HermitianSectionH2.toH1_injective I s.metric ρ a b ha hb

example : Function.Injective (HermitianSectionH2.inclusion (F := Spin4.negativeSpinors)
    (V := V₋) I s.metric ρ a b ha hb) :=
  negativeDonorH2Inclusion_injective s ρ a b ha hb

example : CompleteSpace (HermitianSectionH2.H2 (F := Spin4.negativeSpinors)
    (V := V₋) I s.metric ρ a b ha hb) :=
  HermitianSectionH2.h2Complete I s.metric ρ a b ha hb

example (ψ : Spin4.NegativeSmoothL2 Cₛ s.metric)
    (j : J) (i k : Fin (Module.finrank ℝ E4)) :
    HermitianSectionH2.secondJetCoordinate I s.metric ρ a b ha hb j i k
      (HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ) =
      HermitianSectionH2.secondDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff
        (ha j) (hb j) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
        (toSection I _ ψ) :=
  HermitianSectionH2.secondJetCoordinate_smoothEmbedding I s.metric ρ a b ha hb ψ j i k

end Smoothability.SpinSpinCCompatibility
