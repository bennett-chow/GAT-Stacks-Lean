import Continuation.DiracNegativeFirstJetImage.ActualNegativeCorrectionBound
import Continuation.DiracNegativeFirstJetImage.NegativeImageEstimate
import Continuation.DiracFirstJetImage.NestedCutoffElim

/-! The actual negative first-jet Dirac image has a uniform original Sobolev graph bound. -/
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


/-- A genuine one-step differentiated Dirac estimate. The original smooth Dirac
image, original H1 norms and actual reconstructed first jet are retained. -/
theorem exists_negativeFirstJetDirac_L2_H1_graph_bound
    (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)
    (v : EuStd) (hv : ‖v‖ ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ψ : Spin4.NegativeSmoothL2 Cₛ s.metric,
      ‖D₋ (FirstJetLift.firstJetLift I s.metric c d χ.contMDiff hc hd ψ v)‖ ≤
        B * (‖smoothEmbeddingH1 I s.metric ρ a b ha hb ψ‖ +
          ‖smoothEmbeddingH1 I s.metric ρ a b ha hb (D₋ ψ)‖) := by
  apply NestedChartCutoff.with_nested_chart_cutoff
    (F := Spin4.negativeSpinors) (V := VectorBundleCore.Fiber (Cₛ).negativeCore) I c d χ hc hd
  intro η hηc hηd hη
  have hK := (compact_cutoff_image (C := Cₛ) c d χ hc hd).1
  have hKΩ := (compact_cutoff_image (C := Cₛ) c d χ hc hd).2
  apply Smoothability.DiracFirstJetImage.exists_uniform_image_bound
    (fun ψ => ‖D₋ (FirstJetLift.firstJetLift I s.metric c d χ.contMDiff hc hd ψ v)‖)
    (fun ψ => (eLpNorm (chartCoordinatesLinear I c d χ (toSection I _ ψ)) 2 volume).toReal)
    (fun ψ => (eLpNorm (fun y => fderiv ℝ
      (IndexTheory.Index.FirstOrderGraphMollification.firstOrder
          (fun j => extendedNegativeCoefficient Aₛ s.metric qₛ c d hK hKΩ (some j))
        (extendedNegativeCoefficient Aₛ s.metric qₛ c d hK hKΩ none)
        (fun j => EuclideanSpace.single j 1)
        (chartCoordinatesLinear I c d χ (toSection I _ ψ))) y v) 2 volume).toReal)
    (fun j ψ => (eLpNorm (fun y => fderiv ℝ
      (chartCoordinatesLinear I c d χ (toSection I _ ψ)) y
        (EuclideanSpace.single j 1)) 2 volume).toReal)
  · exact fun _ => norm_nonneg _
  · exact exists_negative_firstJet_chart_norm_bound Aₛ s.metric qₛ hmₛ Rₛ
      c d χ.contMDiff hc hd hK hKΩ Subset.rfl v
  · exact exists_negativeArbitraryCutoffValue_H1_bound s ρ a b ha hb c d χ hc hd
  · exact exists_negativeExtendedDerivative_H1_bound s ρ a b ha hb c d χ η
      hc hd hηc hηd hη hK hKΩ Subset.rfl v hv
  · intro j
    exact exists_negativeArbitraryCutoffDerivative_eLpNorm_H1_bound
      s ρ a b ha hb c d χ hc hd (EuclideanSpace.single j 1) (by simp)
end Smoothability.SpinSpinCCompatibility
