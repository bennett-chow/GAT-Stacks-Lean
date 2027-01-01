import Continuation.DiracSmoothH3.DonorAssembly
import Continuation.DiracSmoothH3.LiftedJetBound
import Continuation.DiracH3Estimate.ActualNegativeFirstJetH1H2Bound
import Continuation.DiracSmoothH2.ActualSmoothH2Bound
import Continuation.DiracH2CutoffJets.ActualH2SecondCoordinateBound

/-! Actual negative ordered third-coordinate estimate for original smooth sections.
The same native connection and actual smooth Dirac occur at every step.
The original H2 lower estimate is applied to the genuine original first-jet lift. -/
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
private local instance smoothH3Borel : MeasurableSpace M := borel M
private local instance smoothH3BorelSpace : BorelSpace M := ⟨rfl⟩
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


/-- Original H1 of the first-jet lift is bounded by original H2 of the input. -/
theorem exists_negativeFirstJet_H1_H2_bound
    (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)
    (v : EuStd) (hv : ‖v‖ ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ψ : Spin4.NegativeSmoothL2 Cₛ s.metric,
      ‖smoothEmbeddingH1 I s.metric ρ a b ha hb
        (FirstJetLift.firstJetLift I s.metric c d χ.contMDiff hc hd ψ v)‖ ≤
        B * ‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ‖ := by
  exact DiracH2CutoffJets.exists_bound_of_lower_and_image
    (S := Spin4.NegativeSmoothL2 Cₛ s.metric)
    (fun ψ => ‖smoothEmbeddingH1 I s.metric ρ a b ha hb
      (FirstJetLift.firstJetLift I s.metric c d χ.contMDiff hc hd ψ v)‖)
    (fun ψ => ‖smoothEmbeddingH1 I s.metric ρ a b ha hb ψ‖)
    (fun ψ => ‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ‖)
    (fun ψ => ‖smoothEmbeddingH1 I s.metric ρ a b ha hb (D₋ ψ)‖)
    (exists_negativeFirstJet_H1_graph_bound s ρ a b ha hb c d χ hc hd v hv)
    (fun ψ => HermitianSectionH2.toH1_norm_le I s.metric ρ a b ha hb
      (HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ))
    (exists_negativeSmoothDirac_H2_H1_bound s ρ a b ha hb)

/-- The literal ordered third coordinate is bounded by the original native H2 graph norms.
The directions are inner v, then w, then outer t; each direction is unit-bounded. -/
theorem exists_negativeThirdCoordinate_H2_Dirac_bound
    (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)
    (v w t : EuStd) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (ht : ‖t‖ ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ψ : Spin4.NegativeSmoothL2 Cₛ s.metric,
      ‖HermitianSectionH3.thirdDerivativeL2Linear I c d χ.contMDiff hc hd v w t
        (toSection I _ ψ)‖ ≤
        B * (‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ‖ +
          ‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb (D₋ ψ)‖) := by
  apply NestedChartCutoff.with_nested_chart_cutoff
    (F := Spin4.negativeSpinors) (V := VectorBundleCore.Fiber (Cₛ).negativeCore)
    I c d χ hc hd
  intro η hηc hηd hη
  exact DiracSmoothH3.exists_recovered_jet_bound
    (S := Spin4.NegativeSmoothL2 Cₛ s.metric)
    (T := Spin4.NegativeSmoothL2 Cₛ s.metric)
    (fun ψ => FirstJetLift.firstJetLift I s.metric c d χ.contMDiff hc hd ψ v)
    (fun ψ => ‖HermitianSectionH3.thirdDerivativeL2Linear I c d χ.contMDiff hc hd
      v w t (toSection I _ ψ)‖)
    (fun ψ => ‖HermitianSectionH2.secondDerivativeL2Linear I c d η.contMDiff
      hηc hηd w t (toSection I _ ψ)‖)
    (fun ψ => ‖smoothEmbeddingH1 I s.metric ρ a b ha hb ψ‖)
    (fun ψ => ‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ‖)
    (fun ψ => ‖smoothEmbeddingH1 I s.metric ρ a b ha hb (D₋ ψ)‖)
    (fun ψ => ‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ‖)
    (fun ψ => ‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb (D₋ ψ)‖)
    (fun ψ => congrArg norm (SmoothH3Assembly.firstJetLift_secondDerivativeL2
      (F := Spin4.negativeSpinors) (V := VectorBundleCore.Fiber (Cₛ).negativeCore)
      I s.metric c d χ.contMDiff hc hd η.contMDiff hηc hηd
      hη.self_of_nhdsSet ψ v w t))
    (exists_negativeSecondCoordinate_H2_bound s ρ a b ha hb c d η hηc hηd w t hw ht)
    (exists_negativeSmoothH2_H1_graph_bound s ρ a b ha hb)
    (exists_negativeFirstJet_H1_H2_bound s ρ a b ha hb c d χ hc hd v hv)
    (exists_negativeFirstJetDirac_H1_H2_graph_bound s ρ a b ha hb c d χ hc hd v hv)
    (fun _ => norm_nonneg _)

end Smoothability.SpinSpinCCompatibility
