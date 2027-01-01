import Continuation.DiracH2SupportedGraph.BoundAssembly
import Continuation.DiracSmoothH2.ActualSmoothH2Bound
import Continuation.DiracH2Upper.EuclideanH2Upper
import Continuation.DiracSupportedGraph.ActualNegativeSupportedBound
import Continuation.DiracSupportedGraph.ActualPositiveSupportedBound
import Continuation.DiracSupportedGraph.ScalarMultiplierIdentities
import Continuation.DiracLocalGraph.OuterCutoff
import Continuation.DiracNegativeFirstJetImage.NegativeCutoffOutput
import Continuation.DiracFirstJetImage.PositiveCutoffOutput
import Continuation.DiracH3Estimate.CoordinateLpNorm

/-! Native supported H2 reconstruction using the original H1-input elliptic estimate.
The cutoff Dirac-image estimate follows the fixed donor's generic two-jet proof.
Only actual Spin-induced geometry is used; no reference connection is substituted. -/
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
private local instance : NormedAddCommGroup Spin4.positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ Spin4.positiveSpinors := inferInstance
private local instance : NormedSpace ℝ Spin4.positiveSpinors := inferInstance
private local instance : NormedAddCommGroup Spin4.negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ Spin4.negativeSpinors := inferInstance
private local instance : NormedSpace ℝ Spin4.negativeSpinors := inferInstance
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
variable (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
  (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
  (hd : tsupport (χ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)
open HermitianScalarMultiplier
local notation "dirs" =>
  (fun i : Fin (Module.finrank ℝ E4) => EuclideanSpace.single i (1 : ℝ))

/-- The original H1 norm of the native Dirac image of a cutoff is controlled by
that cutoff's actual ordinary-L2 value and ordered first and second jets. -/
private theorem exists_negativeCutoffDirac_H1_twoJet_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ψ : Spin4.NegativeSmoothL2 Cₛ s.metric,
      ‖smoothEmbeddingH1 I s.metric ρ a b ha hb
        (D₋ (smoothMultiplier I (riemannianVolumeMeasure I M s.metric) χ.contMDiff ψ))‖ ≤
      B * (‖smoothChartL2 I s.metric c d χ.contMDiff hc hd ψ‖ +
        ∑ i, ‖derivativeL2Linear I c d χ.contMDiff hc hd (dirs i) (toSection I _ ψ)‖ +
        ∑ i, ∑ j, ‖HermitianSectionH2.secondDerivativeL2Linear I c d χ.contMDiff hc hd
          (dirs j) (dirs i) (toSection I _ ψ)‖) := by
  classical
  have houter := exists_native_outer_chart_cutoff s c d χ hc hd
  refine houter.elim fun η houterSpec => ?_
  have hηc := houterSpec.1
  have hηd := houterSpec.2.1
  have hη := houterSpec.2.2.1
  have he : ∀ x ∈ tsupport (χ : M → ℝ), η x = 1 := hη.self_of_nhdsSet
  let K := (fun x => toEuclidean (extChartAt I c x)) '' tsupport (χ : M → ℝ)
  have hK : IsCompact K := (compact_cutoff_image (C := Cₛ) c d (χ : M → ℝ) hc hd).1
  have hKΩ : K ⊆ chartCoefficientDomain (C := Cₛ) c d :=
    (compact_cutoff_image (C := Cₛ) c d (χ : M → ℝ) hc hd).2
  let ac : Fin (Module.finrank ℝ E4) → EuStd →
      Spin4.negativeSpinors →L[ℝ] Spin4.positiveSpinors :=
    fun j => extendedNegativeCoefficient Aₛ s.metric qₛ c d hK hKΩ (some j)
  let bc : EuStd → Spin4.negativeSpinors →L[ℝ] Spin4.positiveSpinors :=
    extendedNegativeCoefficient Aₛ s.metric qₛ c d hK hKΩ none
  have hac j := extendedNegativeCoefficient_properties Aₛ s.metric qₛ Rₛ c d hK hKΩ (some j)
  have hbc := extendedNegativeCoefficient_properties Aₛ s.metric qₛ Rₛ c d hK hKΩ none
  have hupper := EuclideanH2Upper.exists_firstOrder_H2_bound ac bc
    (fun j => (hac j).1) (fun j => (hac j).2.1) hbc.1 hbc.2.1
  refine hupper.elim fun B hupperSpec => ?_
  have hB := hupperSpec.1
  have hbound := hupperSpec.2
  have hrecExists := exists_positiveSupportedSmooth_H1_coordinate_bound
    s ρ a b ha hb c d η hηc hηd
  refine hrecExists.elim fun T hrecExistsSpec => ?_
  have hT := hrecExistsSpec.1
  have hreconstruct := hrecExistsSpec.2
  refine ⟨T * ((1 + Module.finrank ℝ E4) * B), by positivity, ?_⟩
  intro ψ
  let μ := riemannianVolumeMeasure I M s.metric
  let out := D₋ (smoothMultiplier I μ χ.contMDiff ψ)
  let v := chartCoordinatesLinear I c d (χ : M → ℝ) (toSection I μ ψ)
  have hv : ContDiff ℝ ∞ v :=
    chartCoordinates_contDiff I c d χ.contMDiff hc hd (toSection I μ ψ)
  have h0 := chartCoordinates_memLp I c d χ.contMDiff hc hd (toSection I μ ψ)
  have h1 i := chartCoordinates_fderiv_memLp I c d χ.contMDiff hc hd
    (toSection I μ ψ) (dirs i)
  have h2 i j := HermitianSectionH2.secondDerivativeCoordinates_memLp
    I c d χ.contMDiff hc hd (toSection I μ ψ) (dirs j) (dirs i)
  refine (hbound v hv h0 h1 h2).elim fun hp hrest => ?_
  refine hrest.elim fun hp1 hbounds => ?_
  have hp0b := hbounds.1
  have hp1b := hbounds.2
  have hcoord : chartCoordinatesLinear I c d (η : M → ℝ) (toSection I μ out) =
      IndexTheory.Index.FirstOrderGraphMollification.firstOrder ac bc dirs v :=
    negative_cutoff_extended_coordinates_toSection Aₛ s.metric qₛ hmₛ Rₛ
      c d χ hc hd hK hKΩ Subset.rfl η he ψ
  have hsupport : tsupport (fun x => ‖toSection I μ out x‖) ⊆ tsupport (χ : M → ℝ) :=
    (Spin4.WeakDirac4.tsupport_bundleDiracMinus_subset Aₛ s.metric qₛ
      (toSection I μ (smoothMultiplier I μ χ.contMDiff ψ))).trans
        (smoothMultiplier_tsupport_norm I μ χ.contMDiff ψ)
  have hvalue : ‖smoothChartL2 I s.metric c d η.contMDiff hηc hηd out‖ =
      ‖hp.toLp (IndexTheory.Index.FirstOrderGraphMollification.firstOrder ac bc dirs v)‖ := by
    rw [norm_smoothChartL2
      (F := Spin4.positiveSpinors) (V := VectorBundleCore.Fiber (Cₛ).positiveCore)
      I s.metric c d η.contMDiff hηc hηd out, Lp.norm_toLp, hcoord]
  have hpartial i :
      ‖derivativeL2Linear I c d η.contMDiff hηc hηd (dirs i) (toSection I μ out)‖ =
        ‖(hp1 i).toLp (fun x => fderiv ℝ
          (IndexTheory.Index.FirstOrderGraphMollification.firstOrder ac bc dirs v)
          x (dirs i))‖ := by
    rw [norm_derivativeL2Linear
      (F := Spin4.positiveSpinors) (V := VectorBundleCore.Fiber (Cₛ).positiveCore)
      I c d η.contMDiff hηc hηd (dirs i) (toSection I μ out), Lp.norm_toLp, hcoord]
  have hrec := hreconstruct out (fun x hx => he x (hsupport hx))
  have hsumEq := Finset.sum_congr
    (rfl : (Finset.univ : Finset (Fin (Module.finrank ℝ E4))) = Finset.univ)
    (fun i _ => hpartial i)
  have hcoordNorm := congrArg (fun r : ℝ => T * r)
    (congrArg₂ (fun x y : ℝ => x + y) hvalue hsumEq)
  simpa only [Fintype.card_fin, smoothChartL2, derivativeL2Linear,
    HermitianSectionH2.secondDerivativeL2Linear, LinearMap.coe_mk, AddHom.coe_mk,
    Lp.norm_toLp, v, out, μ] using
    DiracH2SupportedGraph.bound_of_uniform_firstJets
      T B _ _ _ _ hT (hrec.trans_eq hcoordNorm) hp0b hp1b

/-- One constant controls the original H2 norm of every smooth negative section supported
where the fixed cutoff is one, using its actual value and all ordered first and second jets. -/
theorem exists_negativeSupportedSmooth_H2_coordinate_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : Spin4.NegativeSmoothL2 Cₛ s.metric,
      (∀ x ∈ tsupport (fun x => ‖toSection I _ ψ x‖), χ x = 1) →
      ‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ‖ ≤
        C * (‖smoothChartL2 I s.metric c d χ.contMDiff hc hd ψ‖ +
          ∑ i, ‖derivativeL2Linear I c d χ.contMDiff hc hd (dirs i) (toSection I _ ψ)‖ +
          ∑ i, ∑ j, ‖HermitianSectionH2.secondDerivativeL2Linear I c d χ.contMDiff hc hd
            (dirs j) (dirs i) (toSection I _ ψ)‖) := by
  have hlowerExists := exists_negativeSmoothH2_H1_graph_bound s ρ a b ha hb
  refine hlowerExists.elim fun P hlowerExistsSpec => ?_
  have hP := hlowerExistsSpec.1
  have hlower := hlowerExistsSpec.2
  have hinputExists := exists_negativeSupportedSmooth_H1_coordinate_bound
    s ρ a b ha hb c d χ hc hd
  refine hinputExists.elim fun L hinputExistsSpec => ?_
  have hL := hinputExistsSpec.1
  have hinput := hinputExistsSpec.2
  have houtputExists := exists_negativeCutoffDirac_H1_twoJet_bound
    s ρ a b ha hb c d χ hc hd
  refine houtputExists.elim fun T houtputExistsSpec => ?_
  have hT := houtputExistsSpec.1
  have houtput := houtputExistsSpec.2
  refine ⟨P * (L + T), mul_nonneg hP (add_nonneg hL hT), ?_⟩
  intro ψ hψ
  have hfix := smoothMultiplier_fixed_of_one_on_tsupport
    I (riemannianVolumeMeasure I M s.metric) χ.contMDiff ψ hψ
  have hout := (congrArg (fun φ =>
    ‖smoothEmbeddingH1 I s.metric ρ a b ha hb (D₋ φ)‖) hfix).symm.trans_le (houtput ψ)
  have hin := hinput ψ hψ
  let N := ‖smoothChartL2 I s.metric c d χ.contMDiff hc hd ψ‖ +
    ∑ i, ‖derivativeL2Linear I c d χ.contMDiff hc hd (dirs i) (toSection I _ ψ)‖ +
    ∑ i, ∑ j, ‖HermitianSectionH2.secondDerivativeL2Linear I c d χ.contMDiff hc hd
      (dirs j) (dirs i) (toSection I _ ψ)‖
  have hfirst : ‖smoothChartL2 I s.metric c d χ.contMDiff hc hd ψ‖ +
      ∑ i, ‖derivativeL2Linear I c d χ.contMDiff hc hd (dirs i) (toSection I _ ψ)‖ ≤ N := by
    exact le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hin' := hin.trans (mul_le_mul_of_nonneg_left hfirst hL)
  exact DiracH2SupportedGraph.bound_of_two_terms
    P L T N _ _ _ hP (hlower ψ) hin' hout

end Smoothability.SpinSpinCCompatibility
