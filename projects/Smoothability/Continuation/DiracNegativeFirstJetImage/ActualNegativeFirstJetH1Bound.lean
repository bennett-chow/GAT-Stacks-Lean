import Continuation.DiracSecondCoordinate.ActualNegativeFirstJetLiftL2
import Continuation.DiracNegativeFirstJetImage.ActualNegativeDiracImageBound
import Continuation.DiracFirstJetImage.SmoothGraphBound
import Continuation.SpinCCompatibility.NativeGraphCompatibility
import Continuation.SpinCCompatibility.NativeTestCompatibility

/-! Actual smooth-section graph estimate and first-jet H1 control. -/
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


/-- The original H1 estimate restricted to the same original smooth sections. -/
theorem exists_negativeSmooth_H1_Dirac_L2_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : Spin4.NegativeSmoothL2 Cₛ s.metric,
      ‖smoothEmbeddingH1 I s.metric ρ a b ha hb ψ‖ ≤ C * (‖D₋ ψ‖ + ‖ψ‖) :=
  Smoothability.DiracFirstJetImage.exists_smooth_graph_bound
    (smoothEmbeddingH1 I s.metric ρ a b ha hb)
    (negativeNativeH1Dirac s ρ a b ha hb) (inclusion I s.metric ρ a b ha hb)
    D₋ (Spin4.positiveSmoothEmbedding Cₛ s.metric) (Spin4.negativeSmoothEmbedding Cₛ s.metric)
    (negativeNativeH1Dirac_testOperator s ρ a b ha hb)
    (fun ψ => inclusion_smoothEmbedding I s.metric ρ a b ha hb ψ)
    (Spin4.positiveSmoothEmbedding Cₛ s.metric).norm_map
    (Spin4.negativeSmoothEmbedding Cₛ s.metric).norm_map
    (exists_norm_negativeH1_le_nativeDirac_add_L2 s ρ a b ha hb)

/-- The actual first-jet lift is controlled in the original H1 norm by the
original section and its original smooth Dirac image in their H1 norms. -/
theorem exists_negativeFirstJet_H1_graph_bound
    (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)
    (v : EuStd) (hv : ‖v‖ ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ψ : Spin4.NegativeSmoothL2 Cₛ s.metric,
      ‖smoothEmbeddingH1 I s.metric ρ a b ha hb
        (FirstJetLift.firstJetLift I s.metric c d χ.contMDiff hc hd ψ v)‖ ≤
        B * (‖smoothEmbeddingH1 I s.metric ρ a b ha hb ψ‖ +
          ‖smoothEmbeddingH1 I s.metric ρ a b ha hb (D₋ ψ)‖) := by
  apply Smoothability.DiracFirstJetImage.exists_two_term_graph_bound
    (fun ψ => ‖smoothEmbeddingH1 I s.metric ρ a b ha hb
      (FirstJetLift.firstJetLift I s.metric c d χ.contMDiff hc hd ψ v)‖)
    (fun ψ => ‖D₋ (FirstJetLift.firstJetLift I s.metric c d χ.contMDiff hc hd ψ v)‖)
    (fun ψ => ‖FirstJetLift.firstJetLift I s.metric c d χ.contMDiff hc hd ψ v‖)
  · exact fun _ => norm_nonneg _
  · exact Smoothability.DiracFirstJetImage.exists_bound_comp
      (fun ψ => ‖smoothEmbeddingH1 I s.metric ρ a b ha hb ψ‖)
      (fun ψ => ‖D₋ ψ‖ + ‖ψ‖) (exists_negativeSmooth_H1_Dirac_L2_bound s ρ a b ha hb)
      (fun ψ => FirstJetLift.firstJetLift I s.metric c d χ.contMDiff hc hd ψ v)
  · exact exists_negativeFirstJetDirac_L2_H1_graph_bound s ρ a b ha hb c d χ hc hd v hv
  · exact exists_negativeFirstJetLift_L2_H1_bound s ρ a b ha hb c d χ hc hd v hv
end Smoothability.SpinSpinCCompatibility
