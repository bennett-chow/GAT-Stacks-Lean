import Continuation.DiracH3Estimate.CoordinateLpNorm
import Continuation.DiracH3Estimate.H1ChartBoundAssembly
import Continuation.DiracH3Estimate.FirstJetH1Estimate
import Continuation.DiracSupportedGraph.ActualPositiveSupportedBound
import Continuation.DiracNegativeFirstJetImage.NegativeSupportedExpression
import Continuation.DiracFirstJetImage.CompactCutoffImage
import Continuation.DiracFirstJetImage.NestedCutoffElim

/-! Actual native negative first-jet Dirac H1 control by explicit chart commutator terms.
This receiving proof supplies all coefficient bounds and the outer cutoff before each section.
It is not yet the H2(psi)+H2(D psi) estimate: second derivatives of P applied to the input
remain explicit. No reference connection is introduced or identified with the native forms. -/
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

/-- Supported reconstruction controls the actual H1 norm by its actual output coordinates. -/
theorem exists_negativeFirstJetDirac_H1_coordinate_bound (v : EuStd) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ ψ : Spin4.NegativeSmoothL2 Cₛ s.metric,
      let u := chartCoordinatesLinear I c d χ
        (toSection I (riemannianVolumeMeasure I M s.metric) ψ)
      ‖smoothEmbeddingH1 I s.metric ρ a b ha hb
        (D₋ (FirstJetLift.firstJetLift I s.metric c d χ.contMDiff hc hd ψ v))‖ ≤
      E * ((eLpNorm (Pχ (fun y => fderiv ℝ u y v)) 2 volume).toReal +
        ∑ k, (eLpNorm (fun x => fderiv ℝ
          (Pχ (fun y => fderiv ℝ u y v)) x (dirs k)) 2 volume).toReal) := by
  classical
  apply NestedChartCutoff.with_nested_chart_cutoff
    (F := Spin4.negativeSpinors) (V := VectorBundleCore.Fiber (Cₛ).negativeCore) I c d χ hc hd
  intro η hηc hηd hη
  have he : ∀ x ∈ tsupport (χ : M → ℝ), η x = 1 :=
    fun x hx => (eventually_nhdsSet_iff_forall.mp hη x hx).self_of_nhds
  refine (exists_positiveSupportedSmooth_H1_coordinate_bound
    s ρ a b ha hb c d η hηc hηd).imp ?_
  intro E hrec
  refine ⟨hrec.1, ?_⟩
  intro ψ
  let t := D₋ (FirstJetLift.firstJetLift I s.metric c d χ.contMDiff hc hd ψ v)
  have ht : ∀ x ∈ tsupport (fun y => ‖toSection I _ t y‖), η x = 1 := by
    intro x hx
    exact he x (negative_firstJet_dirac_tsupport Aₛ s.metric qₛ hmₛ Rₛ
      c d χ.contMDiff hc hd ψ v hx)
  have hc0 := negative_firstJet_extended_coordinates Aₛ s.metric qₛ hmₛ Rₛ
    c d χ.contMDiff hc hd hKχ hKχΩ Subset.rfl (η : M → ℝ) he ψ v
  have hrec' := hrec.2 t ht
  have hvalue := norm_smoothChartL2
    (F := Spin4.positiveSpinors) (V := VectorBundleCore.Fiber (Cₛ).positiveCore)
    I s.metric c d η.contMDiff hηc hηd t
  have hder (k : Fin (Module.finrank ℝ E4)) :=
    norm_derivativeL2Linear
      (F := Spin4.positiveSpinors) (V := VectorBundleCore.Fiber (Cₛ).positiveCore)
      I c d η.contMDiff hηc hηd (dirs k)
      (toSection I (riemannianVolumeMeasure I M s.metric) t)
  have hnorm := congrArg (fun r : ℝ => E * r)
    (congrArg₂ (fun x y : ℝ => x + y) hvalue (Finset.sum_congr
      (rfl : (Finset.univ : Finset (Fin (Module.finrank ℝ E4))) = Finset.univ)
      (fun k _ => hder k)))
  exact (hrec'.trans_eq hnorm).trans_eq (congrArg (fun q : EuStd → Spin4.positiveSpinors =>
    E * ((eLpNorm q 2 volume).toReal + ∑ k, (eLpNorm
      (fun x => fderiv ℝ q x (dirs k)) 2 volume).toReal)) hc0)

/-- One fixed set of constants controls the actual H1 Dirac image of every original
first-jet lift. Every differentiated coefficient term is retained on the right. -/
theorem exists_negativeFirstJetDirac_H1_chart_bound (v : EuStd) :
    ∃ E B : ℝ, ∃ Bk : Fin (Module.finrank ℝ E4) → ℝ,
      0 ≤ E ∧ 0 ≤ B ∧ (∀ k, 0 ≤ Bk k) ∧ ∀ ψ : Spin4.NegativeSmoothL2 Cₛ s.metric,
      let u := chartCoordinatesLinear I c d χ
        (toSection I (riemannianVolumeMeasure I M s.metric) ψ)
      ‖smoothEmbeddingH1 I s.metric ρ a b ha hb
        (D₋ (FirstJetLift.firstJetLift I s.metric c d χ.contMDiff hc hd ψ v))‖ ≤
      E * (B * ((eLpNorm u 2 volume).toReal +
        (eLpNorm (fun y => fderiv ℝ (Pχ u) y v) 2 volume).toReal +
        ∑ j, (eLpNorm (fun y => fderiv ℝ u y (dirs j)) 2 volume).toReal) +
      ∑ k, Bk k * ((eLpNorm u 2 volume).toReal +
        (eLpNorm (fun y => fderiv ℝ u y (dirs k)) 2 volume).toReal +
        (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ (Pχ u) y v) x (dirs k))
          2 volume).toReal +
        ∑ j, ((eLpNorm (fun y => fderiv ℝ u y (dirs j)) 2 volume).toReal +
          (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ u y (dirs j)) x (dirs k))
            2 volume).toReal))) := by
  classical
  let u := fun ψ : Spin4.NegativeSmoothL2 Cₛ s.metric => chartCoordinatesLinear I c d χ
    (toSection I (riemannianVolumeMeasure I M s.metric) ψ)
  apply DiracH3Estimate.exists_uniform_chart_constants
    (fun ψ => ‖smoothEmbeddingH1 I s.metric ρ a b ha hb
      (D₋ (FirstJetLift.firstJetLift I s.metric c d χ.contMDiff hc hd ψ v))‖)
    (fun ψ => (eLpNorm (Pχ (fun y => fderiv ℝ (u ψ) y v)) 2 volume).toReal)
    (fun k ψ => (eLpNorm (fun x => fderiv ℝ
      (Pχ (fun y => fderiv ℝ (u ψ) y v)) x (dirs k)) 2 volume).toReal)
  · exact exists_negativeFirstJetDirac_H1_coordinate_bound s ρ a b ha hb c d χ hc hd v
  · have hae j := (extendedNegativeCoefficient_properties Aₛ s.metric qₛ Rₛ
      c d hKχ hKχΩ (some j)).1
    have haec j := (extendedNegativeCoefficient_properties Aₛ s.metric qₛ Rₛ
      c d hKχ hKχΩ (some j)).2.1
    have hbe := (extendedNegativeCoefficient_properties Aₛ s.metric qₛ Rₛ
      c d hKχ hKχΩ none).1
    have hbec := (extendedNegativeCoefficient_properties Aₛ s.metric qₛ Rₛ
      c d hKχ hKχΩ none).2.1
    obtain ⟨B, hB, hval⟩ := exists_firstJet_image_bound ae be dirs v hae haec hbe hbec
    exact ⟨B, hB, fun ψ => hval (u ψ)
      (chartCoordinates_contDiff I c d χ.contMDiff hc hd (toSection I _ ψ))
      (chartCoordinates_hasCompactSupport I c d hc (toSection I _ ψ))⟩
  · intro k
    have hae j := (extendedNegativeCoefficient_properties Aₛ s.metric qₛ Rₛ
      c d hKχ hKχΩ (some j)).1
    have haec j := (extendedNegativeCoefficient_properties Aₛ s.metric qₛ Rₛ
      c d hKχ hKχΩ (some j)).2.1
    have hbe := (extendedNegativeCoefficient_properties Aₛ s.metric qₛ Rₛ
      c d hKχ hKχΩ none).1
    have hbec := (extendedNegativeCoefficient_properties Aₛ s.metric qₛ Rₛ
      c d hKχ hKχΩ none).2.1
    obtain ⟨B, hB, hder⟩ := exists_firstJet_image_derivative_bound
      ae be dirs v (dirs k) hae haec hbe hbec
    exact ⟨B, hB, fun ψ => hder (u ψ)
      (chartCoordinates_contDiff I c d χ.contMDiff hc hd (toSection I _ ψ))
      (chartCoordinates_hasCompactSupport I c d hc (toSection I _ ψ))⟩

end Smoothability.SpinSpinCCompatibility
