import Continuation.DiracSupportedGraph.SupportedSmoothCoordinateBound
import Continuation.DiracSupportedGraph.BoundComposition
import Continuation.DiracNegativeFirstJetImage.ActualNegativeFirstJetH1Bound
import Continuation.DiracNegativeFirstJetImage.NegativeChartTest
import Continuation.DiracSecondCoordinate.Donor.ChartTestLift
import Mathlib.Tactic.Ring

/-! Original supported chart-test H1 control via the already proved cutoff Dirac estimate. -/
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
private local instance supportedBoundBorel : MeasurableSpace M := borel M
private local instance supportedBoundBorelSpace : BorelSpace M := ⟨rfl⟩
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


open Spin4.DiracChartEstimate4 Spin4.WeakChartTranspose4 ChartTestReconstruction
variable (c d : M) (η : C^∞⟮I, M; ℝ⟯)
  (hηc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source)
  (hηd : tsupport (η : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)

/-- One constant controls every original smooth section supported where the fixed outer cutoff
is one. The coordinates and first derivatives are the original H1 chart producers. -/
theorem exists_negativeSupportedSmooth_H1_coordinate_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : Spin4.NegativeSmoothL2 Cₛ s.metric,
      (∀ x ∈ tsupport (fun x => ‖toSection I _ ψ x‖), η x = 1) →
      ‖smoothEmbeddingH1 I s.metric ρ a b ha hb ψ‖ ≤
        C * (‖smoothChartL2 I s.metric c d η.contMDiff hηc hηd ψ‖ +
          ∑ k : Fin (Module.finrank ℝ E4),
            ‖derivativeL2Linear I c d η.contMDiff hηc hηd (EuclideanSpace.single k 1)
              (toSection I _ ψ)‖) :=
  DiracSupportedGraph.exists_bound_on_comp
    (fun ψ : Spin4.NegativeSmoothL2 Cₛ s.metric =>
      ∀ x ∈ tsupport (fun x => ‖toSection I _ ψ x‖), η x = 1)
    (fun ψ => ‖smoothEmbeddingH1 I s.metric ρ a b ha hb ψ‖)
    (fun ψ => ‖D₋ ψ‖ + ‖ψ‖)
    (fun ψ => ‖smoothChartL2 I s.metric c d η.contMDiff hηc hηd ψ‖ +
      ∑ k : Fin (Module.finrank ℝ E4),
        ‖derivativeL2Linear I c d η.contMDiff hηc hηd (EuclideanSpace.single k 1)
          (toSection I _ ψ)‖)
    (exists_negativeSmooth_H1_Dirac_L2_bound s ρ a b ha hb)
    (Spin4.SupportedCoordinateBound4.exists_negativeSupportedSmooth_Dirac_coordinate_bound
      Aₛ s.metric qₛ hmₛ Rₛ c d η hηc hηd)

include hηc hηd in
/-- One constant bounds every original chart test supported where the fixed outer cutoff is one,
using its actual zero-extended Euclidean value and first partials. No density is asserted. -/
theorem exists_negativeChartTest_H1_firstJet_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ψ : E4 → Spin4.negativeSpinors)
      (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
      (hψt : tsupport ψ ⊆ (extChartAt I c).target)
      (hψd : (extChartAt I c).symm '' tsupport ψ ⊆ s.smoothFrameLiftCover.cover d),
      (∀ x ∈ (extChartAt I c).symm '' tsupport ψ, η x = 1) →
      ‖smoothEmbeddingH1 I s.metric ρ a b ha hb
        (negativeChartTest (C := Cₛ) s.metric c d ψ hψ hψc hψt hψd)‖ ≤
        C * ((eLpNorm (ψ ∘ toEuclidean.symm) 2 (volume : Measure EuStd)).toReal +
          ∑ k : Fin (Module.finrank ℝ E4),
            (eLpNorm (fun y : EuStd => fderiv ℝ (ψ ∘ toEuclidean.symm) y
              (EuclideanSpace.single k 1)) 2 volume).toReal) :=
  Spin4.SupportedCoordinateBound4.exists_negativeChartTest_bound_of_supported
    s.metric c d η hηc hηd
    (fun ψ => ‖smoothEmbeddingH1 I s.metric ρ a b ha hb ψ‖)
    (exists_negativeSupportedSmooth_H1_coordinate_bound s ρ a b ha hb c d η hηc hηd)

end Smoothability.SpinSpinCCompatibility
