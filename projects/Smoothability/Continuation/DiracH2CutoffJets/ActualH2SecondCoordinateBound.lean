import Continuation.DiracH2CutoffJets.H2BoundComposition
import Continuation.DiracFirstJetImage.ActualSecondCoordinateBound
import Continuation.DiracNegativeFirstJetImage.ActualNegativeSecondCoordinateBound
import Continuation.DiracH2Upper.ActualDiracH2H1Bound
import Continuation.DiracH2Completion.H2Projections

/-! Actual arbitrary-cutoff second-coordinate estimates on the original H2.
The smooth graph estimate and native Dirac H2-to-H1 estimate are proved inputs.
This file constructs the uniform bounds; it assumes no new geometric estimate. -/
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
private local instance secondH2Borel : MeasurableSpace M := borel M
private local instance secondH2BorelSpace : BorelSpace M := ⟨rfl⟩
open HermitianSectionL2 HermitianSectionH1 HermitianSectionChartL2
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ s.smoothFrameLiftCover.cover (b j))
attribute [local instance] positiveEnergyH1Inner positiveEnergyL2Inner
  positiveEnergyTargetInner positiveEnergyH1Complete
  negativeEnergyH1Inner negativeEnergyL2Inner negativeEnergyTargetInner negativeEnergyH1Complete

local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)
local notation "Aₛ" => spinCConnectionForms s.smoothFrameLiftCover
local notation "qₛ" => metricCoframe s.smoothFrameLiftCover
local notation "hmₛ" => spinCCocycle_matchesCoframes s.smoothFrameLiftCover
local notation "Rₛ" => spinCFrameRegularity s.smoothFrameLiftCover
local notation "D₊" => Spin4.WeakDirac4.positiveTestOperator Aₛ s.metric qₛ hmₛ Rₛ
local notation "D₋" => Spin4.WeakDirac4.negativeTestOperator Aₛ s.metric qₛ hmₛ Rₛ

/-- The actual ordered second derivative at any supported cutoff is bounded
by the unchanged original positive H2 norm, for unit-bounded directions. -/
theorem exists_positiveSecondCoordinate_H2_bound
    (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)
    (v w : EuStd) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : Spin4.PositiveSmoothL2 Cₛ s.metric,
      ‖HermitianSectionH2.secondDerivativeL2Linear I c d χ.contMDiff hc hd v w
        (toSection I _ ψ)‖ ≤
        C * ‖HermitianSectionH2.smoothEmbeddingH2
          (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb ψ‖ := by
  exact Smoothability.DiracH2CutoffJets.exists_bound_of_lower_and_image
    (S := Spin4.PositiveSmoothL2 Cₛ s.metric)
    (fun ψ => ‖HermitianSectionH2.secondDerivativeL2Linear
      I c d χ.contMDiff hc hd v w (toSection I _ ψ)‖)
    (fun ψ => ‖smoothEmbeddingH1 (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb ψ‖)
    (fun ψ => ‖HermitianSectionH2.smoothEmbeddingH2
      (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb ψ‖)
    (fun ψ => ‖smoothEmbeddingH1 (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb (D₊ ψ)‖)
    (exists_positiveSecondCoordinate_H1_Dirac_bound s ρ a b ha hb c d χ hc hd v w hv hw)
    (fun ψ => HermitianSectionH2.toH1_norm_le
      (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb
      (HermitianSectionH2.smoothEmbeddingH2
        (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb ψ))
    (exists_positiveSmoothDirac_H2_H1_bound s ρ a b ha hb)

/-- The actual ordered second derivative at any supported cutoff is bounded
by the unchanged original negative H2 norm, for unit-bounded directions. -/
theorem exists_negativeSecondCoordinate_H2_bound
    (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)
    (v w : EuStd) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : Spin4.NegativeSmoothL2 Cₛ s.metric,
      ‖HermitianSectionH2.secondDerivativeL2Linear I c d χ.contMDiff hc hd v w
        (toSection I _ ψ)‖ ≤
        C * ‖HermitianSectionH2.smoothEmbeddingH2
          (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb ψ‖ := by
  exact Smoothability.DiracH2CutoffJets.exists_bound_of_lower_and_image
    (S := Spin4.NegativeSmoothL2 Cₛ s.metric)
    (fun ψ => ‖HermitianSectionH2.secondDerivativeL2Linear
      I c d χ.contMDiff hc hd v w (toSection I _ ψ)‖)
    (fun ψ => ‖smoothEmbeddingH1 (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb ψ‖)
    (fun ψ => ‖HermitianSectionH2.smoothEmbeddingH2
      (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb ψ‖)
    (fun ψ => ‖smoothEmbeddingH1 (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb (D₋ ψ)‖)
    (exists_negativeSecondCoordinate_H1_Dirac_bound s ρ a b ha hb c d χ hc hd v w hv hw)
    (fun ψ => HermitianSectionH2.toH1_norm_le
      (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb
      (HermitianSectionH2.smoothEmbeddingH2
        (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb ψ))
    (exists_negativeSmoothDirac_H2_H1_bound s ρ a b ha hb)

end Smoothability.SpinSpinCCompatibility
