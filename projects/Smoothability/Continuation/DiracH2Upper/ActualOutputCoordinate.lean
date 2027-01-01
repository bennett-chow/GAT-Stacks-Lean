import Continuation.DiracH2Upper.ActualDefiningExpression
import Continuation.DiracH2Upper.GenericOutputCoordinate
import Continuation.DiracH2Upper.UpperCorrection
import Continuation.DiracH2Upper.ValueCorrection
import Continuation.DiracFirstJetImage.ActualCorrectionBound
import Continuation.DiracNegativeFirstJetImage.ActualNegativeCorrectionBound
import Continuation.DiracFirstJetImage.NestedCutoffElim

/-! Actual native Dirac defining output coordinates, using original H2 only for
its defining cutoff and original H1 for the outer compact-matrix correction. -/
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
private local instance h2OutputBorel : MeasurableSpace M := borel M
private local instance h2OutputBorelSpace : BorelSpace M := ⟨rfl⟩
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


/-- Each genuine defining H1 output coordinate is controlled by original H2.
The outer cutoff correction uses only accepted H1 input estimates. -/
theorem exists_positiveDefiningOutputCoordinate_H2_bound
    (j : J) (i : Option (Fin (Module.finrank ℝ E4))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ψ : Spin4.PositiveSmoothL2 Cₛ s.metric,
      ‖(HermitianSectionH1.graphMap I s.metric ρ a b ha hb (D₊ ψ)).snd (j, i)‖ ≤
        B * ‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ‖ := by
  classical
  let χ : C^∞⟮I, M; ℝ⟯ := ⟨ρ j, (ρ j).contMDiff⟩
  apply NestedChartCutoff.with_nested_chart_cutoff
    (F := Spin4.positiveSpinors) (V := V₊)
    I (a j) (b j) χ (ha j) (hb j)
  intro η hηa hηb hη
  have hK := (compact_cutoff_image (C := Cₛ) (a j) (b j) χ (ha j) (hb j)).1
  have hKΩ := (compact_cutoff_image (C := Cₛ) (a j) (b j) χ (ha j) (hb j)).2
  let ac : Fin (Module.finrank ℝ E4) → EuStd →
      Spin4.positiveSpinors →L[ℝ] Spin4.negativeSpinors := fun k =>
    extendedPositiveCoefficient Aₛ s.metric qₛ (a j) (b j) hK hKΩ (some k)
  let bc := extendedPositiveCoefficient Aₛ s.metric qₛ (a j) (b j) hK hKΩ none
  have hac k := extendedPositiveCoefficient_properties Aₛ s.metric qₛ Rₛ
    (a j) (b j) hK hKΩ (some k)
  have hbc := extendedPositiveCoefficient_properties Aₛ s.metric qₛ Rₛ
    (a j) (b j) hK hKΩ none
  let Bm := positiveExtended (C := Cₛ) s.metric qₛ χ (a j) (b j) hK hKΩ
  have hBm := positiveExtended_properties Aₛ s.metric qₛ Rₛ χ (a j) (b j) hK hKΩ
  let u := fun ψ : Spin4.PositiveSmoothL2 Cₛ s.metric =>
    chartCoordinatesLinear I (a j) (b j) η (toSection I _ ψ)
  let p := fun ψ : Spin4.PositiveSmoothL2 Cₛ s.metric =>
    IndexTheory.Index.FirstOrderGraphMollification.firstOrder ac bc
      (fun k => EuclideanSpace.single k 1)
      (chartCoordinatesLinear I (a j) (b j) χ (toSection I _ ψ))
  let f := fun ψ : Spin4.PositiveSmoothL2 Cₛ s.metric =>
    chartCoordinatesLinear I (a j) (b j) χ (toSection I _ (D₊ ψ))
  let N := fun ψ : Spin4.PositiveSmoothL2 Cₛ s.metric =>
    ‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ‖
  have hu ψ : ContDiff ℝ ∞ (u ψ) :=
    chartCoordinates_contDiff I (a j) (b j) η.contMDiff hηa hηb (toSection I _ ψ)
  have huc ψ : HasCompactSupport (u ψ) :=
    chartCoordinates_hasCompactSupport I (a j) (b j) hηa (toSection I _ ψ)
  have hp ψ : ContDiff ℝ ∞ (p ψ) :=
    FirstOrderJetEstimate.contDiff_firstOrder ac bc _ (fun k => (hac k).1) hbc.1
      (chartCoordinates_contDiff I (a j) (b j) χ.contMDiff (ha j) (hb j) (toSection I _ ψ))
  have hpc ψ : HasCompactSupport (p ψ) :=
    (chartCoordinates_hasCompactSupport I (a j) (b j) (ha j) (toSection I _ ψ)).of_isClosed_subset
      (isClosed_tsupport _) (SupportedMollification.tsupport_firstOrder_subset ac bc _ _)
  have hid ψ : p ψ = fun y => f ψ y + Bm y (u ψ y) :=
    (positive_cutoff_extended_coordinates_toSection Aₛ s.metric qₛ hmₛ Rₛ
      (a j) (b j) χ (ha j) (hb j) hK hKΩ Subset.rfl η hη.self_of_nhdsSet ψ).symm.trans
      (positiveCutoff_coordinates_extended Aₛ s.metric qₛ hmₛ Rₛ
        (a j) (b j) χ (hb j) hK hKΩ Subset.rfl η hη (toSection I _ ψ))
  exact Smoothability.DiracH2Upper.exists_output_coordinate_bound
    (S := Spin4.PositiveSmoothL2 Cₛ s.metric)
    (F := Spin4.positiveSpinors) (G := Spin4.negativeSpinors)
    (n := Module.finrank ℝ E4)
    Bm hBm.1 hBm.2.1 u p f hu huc hp hpc
    (fun ψ => chartCoordinates_memLp I (a j) (b j) χ.contMDiff
      (ha j) (hb j) (toSection I _ (D₊ ψ)))
    hid N (fun ψ => ‖smoothEmbeddingH1 I s.metric ρ a b ha hb ψ‖)
    (fun _ => norm_nonneg _)
    (fun ψ => H2JetNorm.smooth_oldH1_le_H2 I s.metric ρ a b ha hb ψ)
    (exists_positiveDefiningExpression_H2_bound s ρ a b ha hb j hK hKΩ)
    (exists_positiveArbitraryCutoffValue_H1_bound
      s ρ a b ha hb (a j) (b j) η hηa hηb)
    (fun k => exists_positiveArbitraryCutoffDerivative_eLpNorm_H1_bound
      s ρ a b ha hb (a j) (b j) η hηa hηb (EuclideanSpace.single k 1) (by simp))
    (fun i ψ => ‖(HermitianSectionH1.graphMap I s.metric ρ a b ha hb (D₊ ψ)).snd (j, i)‖)
    (fun ψ => by
      change ‖smoothChartL2 I s.metric (a j) (b j) χ.contMDiff
        (ha j) (hb j) (D₊ ψ)‖ = _
      simp only [smoothChartL2, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, f])
    (fun k ψ => by
      change ‖derivativeL2Linear I (a j) (b j) χ.contMDiff
        (ha j) (hb j) (EuclideanSpace.single k 1) (toSection I _ (D₊ ψ))‖ = _
      simp only [derivativeL2Linear, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, f])
    i

/-- Each genuine defining H1 output coordinate is controlled by original H2.
The outer cutoff correction uses only accepted H1 input estimates. -/
theorem exists_negativeDefiningOutputCoordinate_H2_bound
    (j : J) (i : Option (Fin (Module.finrank ℝ E4))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ψ : Spin4.NegativeSmoothL2 Cₛ s.metric,
      ‖(HermitianSectionH1.graphMap I s.metric ρ a b ha hb (D₋ ψ)).snd (j, i)‖ ≤
        B * ‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ‖ := by
  classical
  let χ : C^∞⟮I, M; ℝ⟯ := ⟨ρ j, (ρ j).contMDiff⟩
  apply NestedChartCutoff.with_nested_chart_cutoff
    (F := Spin4.negativeSpinors) (V := V₋)
    I (a j) (b j) χ (ha j) (hb j)
  intro η hηa hηb hη
  have hK := (compact_cutoff_image (C := Cₛ) (a j) (b j) χ (ha j) (hb j)).1
  have hKΩ := (compact_cutoff_image (C := Cₛ) (a j) (b j) χ (ha j) (hb j)).2
  let ac : Fin (Module.finrank ℝ E4) → EuStd →
      Spin4.negativeSpinors →L[ℝ] Spin4.positiveSpinors := fun k =>
    extendedNegativeCoefficient Aₛ s.metric qₛ (a j) (b j) hK hKΩ (some k)
  let bc := extendedNegativeCoefficient Aₛ s.metric qₛ (a j) (b j) hK hKΩ none
  have hac k := extendedNegativeCoefficient_properties Aₛ s.metric qₛ Rₛ
    (a j) (b j) hK hKΩ (some k)
  have hbc := extendedNegativeCoefficient_properties Aₛ s.metric qₛ Rₛ
    (a j) (b j) hK hKΩ none
  let Bm := negativeExtended (C := Cₛ) s.metric qₛ χ (a j) (b j) hK hKΩ
  have hBm := negativeExtended_properties Aₛ s.metric qₛ Rₛ χ (a j) (b j) hK hKΩ
  let u := fun ψ : Spin4.NegativeSmoothL2 Cₛ s.metric =>
    chartCoordinatesLinear I (a j) (b j) η (toSection I _ ψ)
  let p := fun ψ : Spin4.NegativeSmoothL2 Cₛ s.metric =>
    IndexTheory.Index.FirstOrderGraphMollification.firstOrder ac bc
      (fun k => EuclideanSpace.single k 1)
      (chartCoordinatesLinear I (a j) (b j) χ (toSection I _ ψ))
  let f := fun ψ : Spin4.NegativeSmoothL2 Cₛ s.metric =>
    chartCoordinatesLinear I (a j) (b j) χ (toSection I _ (D₋ ψ))
  let N := fun ψ : Spin4.NegativeSmoothL2 Cₛ s.metric =>
    ‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ‖
  have hu ψ : ContDiff ℝ ∞ (u ψ) :=
    chartCoordinates_contDiff I (a j) (b j) η.contMDiff hηa hηb (toSection I _ ψ)
  have huc ψ : HasCompactSupport (u ψ) :=
    chartCoordinates_hasCompactSupport I (a j) (b j) hηa (toSection I _ ψ)
  have hp ψ : ContDiff ℝ ∞ (p ψ) :=
    FirstOrderJetEstimate.contDiff_firstOrder ac bc _ (fun k => (hac k).1) hbc.1
      (chartCoordinates_contDiff I (a j) (b j) χ.contMDiff (ha j) (hb j) (toSection I _ ψ))
  have hpc ψ : HasCompactSupport (p ψ) :=
    (chartCoordinates_hasCompactSupport I (a j) (b j) (ha j) (toSection I _ ψ)).of_isClosed_subset
      (isClosed_tsupport _) (SupportedMollification.tsupport_firstOrder_subset ac bc _ _)
  have hid ψ : p ψ = fun y => f ψ y + Bm y (u ψ y) :=
    (negative_cutoff_extended_coordinates_toSection Aₛ s.metric qₛ hmₛ Rₛ
      (a j) (b j) χ (ha j) (hb j) hK hKΩ Subset.rfl η hη.self_of_nhdsSet ψ).symm.trans
      (negativeCutoff_coordinates_extended Aₛ s.metric qₛ hmₛ Rₛ
        (a j) (b j) χ (hb j) hK hKΩ Subset.rfl η hη (toSection I _ ψ))
  exact Smoothability.DiracH2Upper.exists_output_coordinate_bound
    (S := Spin4.NegativeSmoothL2 Cₛ s.metric)
    (F := Spin4.negativeSpinors) (G := Spin4.positiveSpinors)
    (n := Module.finrank ℝ E4)
    Bm hBm.1 hBm.2.1 u p f hu huc hp hpc
    (fun ψ => chartCoordinates_memLp I (a j) (b j) χ.contMDiff
      (ha j) (hb j) (toSection I _ (D₋ ψ)))
    hid N (fun ψ => ‖smoothEmbeddingH1 I s.metric ρ a b ha hb ψ‖)
    (fun _ => norm_nonneg _)
    (fun ψ => H2JetNorm.smooth_oldH1_le_H2 I s.metric ρ a b ha hb ψ)
    (exists_negativeDefiningExpression_H2_bound s ρ a b ha hb j hK hKΩ)
    (exists_negativeArbitraryCutoffValue_H1_bound
      s ρ a b ha hb (a j) (b j) η hηa hηb)
    (fun k => exists_negativeArbitraryCutoffDerivative_eLpNorm_H1_bound
      s ρ a b ha hb (a j) (b j) η hηa hηb (EuclideanSpace.single k 1) (by simp))
    (fun i ψ => ‖(HermitianSectionH1.graphMap I s.metric ρ a b ha hb (D₋ ψ)).snd (j, i)‖)
    (fun ψ => by
      change ‖smoothChartL2 I s.metric (a j) (b j) χ.contMDiff
        (ha j) (hb j) (D₋ ψ)‖ = _
      simp only [smoothChartL2, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, f])
    (fun k ψ => by
      change ‖derivativeL2Linear I (a j) (b j) χ.contMDiff
        (ha j) (hb j) (EuclideanSpace.single k 1) (toSection I _ (D₋ ψ))‖ = _
      simp only [derivativeL2Linear, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, f])
    i

end Smoothability.SpinSpinCCompatibility
