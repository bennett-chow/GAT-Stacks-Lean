import Continuation.DiracH3Estimate.All
import Continuation.DiracH2Operator.All

/-! Basis-direction consumers use the actual completed H2-to-H1 Dirac operator. -/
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


example (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)
    (i : Fin (Module.finrank ℝ E4)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : Spin4.PositiveSmoothL2 Cₛ s.metric,
      ‖positiveNativeH2Dirac s ρ a b ha hb
        (HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb
          (FirstJetLift.firstJetLift I s.metric c d χ.contMDiff hc hd ψ
            (EuclideanSpace.single i 1)))‖ ≤
        C * (‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ‖ +
          ‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb (D₊ ψ)‖) := by
  refine (exists_positiveFirstJetDirac_H1_H2_graph_bound s ρ a b ha hb c d χ hc hd
    (EuclideanSpace.single i 1) (by simp)).imp ?_
  intro C hC
  refine ⟨hC.1, fun ψ => ?_⟩
  exact (congrArg norm (positiveNativeH2Dirac_smooth s ρ a b ha hb
    (FirstJetLift.firstJetLift I s.metric c d χ.contMDiff hc hd ψ
      (EuclideanSpace.single i 1)))).le.trans (hC.2 ψ)


example (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)
    (i : Fin (Module.finrank ℝ E4)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : Spin4.NegativeSmoothL2 Cₛ s.metric,
      ‖negativeNativeH2Dirac s ρ a b ha hb
        (HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb
          (FirstJetLift.firstJetLift I s.metric c d χ.contMDiff hc hd ψ
            (EuclideanSpace.single i 1)))‖ ≤
        C * (‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ‖ +
          ‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb (D₋ ψ)‖) := by
  refine (exists_negativeFirstJetDirac_H1_H2_graph_bound s ρ a b ha hb c d χ hc hd
    (EuclideanSpace.single i 1) (by simp)).imp ?_
  intro C hC
  refine ⟨hC.1, fun ψ => ?_⟩
  exact (congrArg norm (negativeNativeH2Dirac_smooth s ρ a b ha hb
    (FirstJetLift.firstJetLift I s.metric c d χ.contMDiff hc hd ψ
      (EuclideanSpace.single i 1)))).le.trans (hC.2 ψ)

end Smoothability.SpinSpinCCompatibility
