import Continuation.DiracH2Upper.ActualOutputCoordinate
import Continuation.DiracH2Upper.GenericFiniteNormAssembly
import Continuation.SpinCCompatibility.Donor.DiracGlobalBound

/-! Actual chiral Dirac H2-to-H1 upper bounds on the unchanged smooth carriers.
All coordinate and global L2 estimates are proved producers; no bound is assumed. -/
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
private local instance diracH2H1Borel : MeasurableSpace M := borel M
private local instance diracH2H1BorelSpace : BorelSpace M := ⟨rfl⟩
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
local notation "Aₛ" => spinCConnectionForms s.smoothFrameLiftCover
local notation "qₛ" => metricCoframe s.smoothFrameLiftCover
local notation "hmₛ" => spinCCocycle_matchesCoframes s.smoothFrameLiftCover
local notation "Rₛ" => spinCFrameRegularity s.smoothFrameLiftCover
local notation "D₊" => Spin4.WeakDirac4.positiveTestOperator Aₛ s.metric qₛ hmₛ Rₛ
local notation "D₋" => Spin4.WeakDirac4.negativeTestOperator Aₛ s.metric qₛ hmₛ Rₛ


/-- The original smooth native positive Dirac is bounded from the literal
original minimal H2 norm into the original opposite chiral H1 norm. -/
theorem exists_positiveSmoothDirac_H2_H1_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : Spin4.PositiveSmoothL2 Cₛ s.metric,
      ‖smoothEmbeddingH1 I s.metric ρ a b ha hb (D₊ ψ)‖ ≤
        C * ‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ‖ := by
  exact Smoothability.DiracH2Upper.exists_finite_output_bound
    (S := Spin4.PositiveSmoothL2 Cₛ s.metric)
    (K := J × Option (Fin (Module.finrank ℝ E4)))
    (fun ψ => ‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ‖)
    (fun ψ => ‖smoothEmbeddingH1 I s.metric ρ a b ha hb ψ‖)
    (fun ψ => ‖smoothEmbeddingH1 I s.metric ρ a b ha hb (D₊ ψ)‖)
    (fun ψ => ‖D₊ ψ‖)
    (fun ji ψ => ‖(HermitianSectionH1.graphMap I s.metric ρ a b ha hb (D₊ ψ)).snd ji‖)
    (fun ψ => H2JetNorm.smooth_oldH1_le_H2 I s.metric ρ a b ha hb ψ)
    (Spin4.DiracChartEstimate4.exists_norm_positiveTestOperator_le_H1
      Aₛ s.metric qₛ hmₛ Rₛ ρ a b ha hb)
    (fun ji => exists_positiveDefiningOutputCoordinate_H2_bound s ρ a b ha hb ji.1 ji.2)
    (fun ψ => H2JetNorm.smooth_oldH1_le_value_add_coordinates
      I s.metric ρ a b ha hb (D₊ ψ))

/-- The original smooth native negative Dirac is bounded from the literal
original minimal H2 norm into the original opposite chiral H1 norm. -/
theorem exists_negativeSmoothDirac_H2_H1_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : Spin4.NegativeSmoothL2 Cₛ s.metric,
      ‖smoothEmbeddingH1 I s.metric ρ a b ha hb (D₋ ψ)‖ ≤
        C * ‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ‖ := by
  exact Smoothability.DiracH2Upper.exists_finite_output_bound
    (S := Spin4.NegativeSmoothL2 Cₛ s.metric)
    (K := J × Option (Fin (Module.finrank ℝ E4)))
    (fun ψ => ‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ‖)
    (fun ψ => ‖smoothEmbeddingH1 I s.metric ρ a b ha hb ψ‖)
    (fun ψ => ‖smoothEmbeddingH1 I s.metric ρ a b ha hb (D₋ ψ)‖)
    (fun ψ => ‖D₋ ψ‖)
    (fun ji ψ => ‖(HermitianSectionH1.graphMap I s.metric ρ a b ha hb (D₋ ψ)).snd ji‖)
    (fun ψ => H2JetNorm.smooth_oldH1_le_H2 I s.metric ρ a b ha hb ψ)
    (Spin4.DiracChartEstimate4.exists_norm_negativeTestOperator_le_H1
      Aₛ s.metric qₛ hmₛ Rₛ ρ a b ha hb)
    (fun ji => exists_negativeDefiningOutputCoordinate_H2_bound s ρ a b ha hb ji.1 ji.2)
    (fun ψ => H2JetNorm.smooth_oldH1_le_value_add_coordinates
      I s.metric ρ a b ha hb (D₋ ψ))

end Smoothability.SpinSpinCCompatibility
