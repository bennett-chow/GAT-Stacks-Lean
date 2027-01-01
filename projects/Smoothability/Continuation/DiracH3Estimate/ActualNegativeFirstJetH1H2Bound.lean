import Continuation.DiracH3Estimate.ActualNegativeH2SecondCorrection
import Continuation.DiracH3Estimate.ActualNegativeFirstJetH1ChartBound

/-! Native negative first-jet Dirac H1 control by the unchanged original H2 input/image graph norm.
The proof realizes every chart bound and uses the same actual operator and coefficient choices.
No reference-form equality, desired higher estimate, or local approximation is assumed. -/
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
private local instance firstJetH1Borel : MeasurableSpace M := borel M
private local instance firstJetH1BorelSpace : BorelSpace M := ⟨rfl⟩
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


open FirstOrderJetEstimate FirstJetH1Estimate
variable (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
  (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
  (hd : tsupport (χ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)
local notation "hKχ" => And.left (compact_cutoff_image (C := Cₛ) c d χ hc hd)
local notation "hKχΩ" => And.right (compact_cutoff_image (C := Cₛ) c d χ hc hd)
local notation "ae" => (fun j =>
  extendedNegativeCoefficient Aₛ s.metric qₛ c d hKχ hKχΩ (some j))
local notation "be" => extendedNegativeCoefficient Aₛ s.metric qₛ c d hKχ hKχΩ none
local notation "dirs" => (fun j : Fin (Module.finrank ℝ E4) => EuclideanSpace.single j (1 : ℝ))
local notation "Pχ" => IndexTheory.Index.FirstOrderGraphMollification.firstOrder ae be dirs

open Smoothability.DiracH3Estimate

/-- The actual negative Dirac image of every original first-jet lift has one uniform H1
bound by original H2 norms of the input and its actual negative Dirac image. -/
theorem exists_negativeFirstJetDirac_H1_H2_graph_bound (v : EuStd) (hv : ‖v‖ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : Spin4.NegativeSmoothL2 Cₛ s.metric,
      ‖smoothEmbeddingH1 I s.metric ρ a b ha hb
        (D₋ (FirstJetLift.firstJetLift I s.metric c d χ.contMDiff hc hd ψ v))‖ ≤
      C * (‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ‖ +
        ‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb (D₋ ψ)‖) := by
  classical
  apply NestedChartCutoff.with_nested_chart_cutoff
    (F := Spin4.negativeSpinors) (V := VectorBundleCore.Fiber (Cₛ).negativeCore) I c d χ hc hd
  intro η hηc hηd hη
  let qχ := fun ψ : Spin4.NegativeSmoothL2 Cₛ s.metric =>
    chartCoordinatesLinear I c d χ (toSection I (riemannianVolumeMeasure I M s.metric) ψ)
  let N := fun ψ : Spin4.NegativeSmoothL2 Cₛ s.metric =>
    ‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ‖ +
      ‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb (D₋ ψ)‖
  let U := fun ψ => (eLpNorm (qχ ψ) 2 volume).toReal
  let F := fun ψ => (eLpNorm (fun y => fderiv ℝ (Pχ (qχ ψ)) y v) 2 volume).toReal
  let W := fun j ψ => (eLpNorm (fun y => fderiv ℝ (qχ ψ) y (dirs j)) 2 volume).toReal
  let T := fun k ψ => (eLpNorm
    (fun x => fderiv ℝ (fun y => fderiv ℝ (Pχ (qχ ψ)) y v) x (dirs k)) 2 volume).toReal
  let S := fun j k ψ => (eLpNorm
    (fun x => fderiv ℝ (fun y => fderiv ℝ (qχ ψ) y (dirs j)) x (dirs k)) 2 volume).toReal
  have hN (ψ : Spin4.NegativeSmoothL2 Cₛ s.metric) :
      ‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ‖ ≤ N ψ :=
    le_add_of_nonneg_right (norm_nonneg _)
  have hU : ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ, U ψ ≤ C * N ψ :=
    exists_bound_mono
      (exists_negativeArbitraryCutoffValue_H2_bound s ρ a b ha hb c d χ hc hd) hN
  have hF : ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ, F ψ ≤ C * N ψ :=
    exists_bound_mono
      (exists_negativeExtendedDerivative_H1_bound s ρ a b ha hb c d χ η
        hc hd hηc hηd hη hKχ hKχΩ Subset.rfl v hv)
      (fun ψ => add_le_add
        (HermitianSectionH2.toH1_norm_le I s.metric ρ a b ha hb
          (HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ))
        (HermitianSectionH2.toH1_norm_le I s.metric ρ a b ha hb
          (HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb (D₋ ψ))))
  have hW (j : Fin (Module.finrank ℝ E4)) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ, W j ψ ≤ C * N ψ :=
    exists_bound_mono (exists_negativeArbitraryCutoffDerivative_eLpNorm_H2_bound
      s ρ a b ha hb c d χ hc hd (dirs j) (by simp)) hN
  have hT (k : Fin (Module.finrank ℝ E4)) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ, T k ψ ≤ C * N ψ :=
    exists_negativeExtendedSecondDerivative_H2_bound s ρ a b ha hb c d χ η
      hc hd hηc hηd hη hKχ hKχΩ Subset.rfl v (dirs k) hv (by simp)
  have hS (j k : Fin (Module.finrank ℝ E4)) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ, S j k ψ ≤ C * N ψ :=
    exists_bound_mono (exists_negativeSecondCoordinate_eLpNorm_H2_bound
      s ρ a b ha hb c d χ hc hd (dirs j) (dirs k) (by simp) (by simp)) hN
  have hbase : ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ,
      U ψ + F ψ + ∑ j, W j ψ ≤ C * N ψ :=
    exists_bound_add (exists_bound_add hU hF) (exists_bound_sum hW)
  have hjets (k : Fin (Module.finrank ℝ E4)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ,
      U ψ + W k ψ + T k ψ + ∑ j, (W j ψ + S j k ψ) ≤ C * N ψ :=
    exists_bound_add (exists_bound_add (exists_bound_add hU (hW k)) (hT k))
      (exists_bound_sum fun j => exists_bound_add (hW j) (hS j k))
  exact exists_bound_of_weighted_chart
    (fun ψ => ‖smoothEmbeddingH1 I s.metric ρ a b ha hb
      (D₋ (FirstJetLift.firstJetLift I s.metric c d χ.contMDiff hc hd ψ v))‖)
    N (fun ψ => U ψ + F ψ + ∑ j, W j ψ)
    (fun k ψ => U ψ + W k ψ + T k ψ + ∑ j, (W j ψ + S j k ψ))
    (exists_negativeFirstJetDirac_H1_chart_bound s ρ a b ha hb c d χ hc hd v)
    hbase hjets

end Smoothability.SpinSpinCCompatibility
