import Continuation.DiracSmoothH2.H2NormAssembly
import Continuation.DiracSmoothH2.FiniteSumBound
import Continuation.DiracFirstJetImage.ActualSecondCoordinateBound
import Continuation.DiracNegativeFirstJetImage.ActualNegativeSecondCoordinateBound

/-! Actual finite second-jet aggregation and original smooth H2 norm estimates.
New receiving proofs use the proved literal ordered derivatives and the original donor H2 norm.
No weak H2 realization or strong graph approximation is assumed. -/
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
private local instance smoothH2Borel : MeasurableSpace M := borel M
private local instance smoothH2BorelSpace : BorelSpace M := ⟨rfl⟩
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


/-- The unaveraged finite sum of ALL defining-chart ordered second derivatives
has one bound chosen before the original smooth positive section. -/
theorem exists_positiveSecondJetSum_H1_graph_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ψ : Spin4.PositiveSmoothL2 Cₛ s.metric,
      (∑ ji : J × (Fin (Module.finrank ℝ E4) × Fin (Module.finrank ℝ E4)),
        ‖HermitianSectionH2.secondDerivativeL2Linear I (a ji.1) (b ji.1)
          (ρ ji.1).contMDiff (ha ji.1) (hb ji.1)
          (EuclideanSpace.single ji.2.1 1) (EuclideanSpace.single ji.2.2 1)
          (toSection I _ ψ)‖) ≤
        B * (‖smoothEmbeddingH1 I s.metric ρ a b ha hb ψ‖ +
          ‖smoothEmbeddingH1 I s.metric ρ a b ha hb (D₊ ψ)‖) := by
  apply Smoothability.DiracSmoothH2.exists_finite_sum_bound
  intro ji
  exact exists_positiveSecondCoordinate_H1_Dirac_bound s ρ a b ha hb
    (a ji.1) (b ji.1) ⟨ρ ji.1, (ρ ji.1).contMDiff⟩ (ha ji.1) (hb ji.1)
    (EuclideanSpace.single ji.2.1 1) (EuclideanSpace.single ji.2.2 1)
    (by simp) (by simp)

/-- A smooth elliptic estimate for the literal original minimal H2 norm.
This retains the actual negative Dirac image and its unchanged H1 norm. -/
theorem exists_positiveSmoothH2_H1_graph_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ψ : Spin4.PositiveSmoothL2 Cₛ s.metric,
      ‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ‖ ≤
        B * (‖smoothEmbeddingH1 I s.metric ρ a b ha hb ψ‖ +
          ‖smoothEmbeddingH1 I s.metric ρ a b ha hb (D₊ ψ)‖) := by
  apply Smoothability.DiracSmoothH2.exists_norm_bound_of_finite_sum
    (fun ψ => ‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ‖)
    (fun ψ => ‖smoothEmbeddingH1 I s.metric ρ a b ha hb ψ‖)
    (fun ψ => ‖smoothEmbeddingH1 I s.metric ρ a b ha hb (D₊ ψ)‖)
    (fun ψ => ∑ ji : J × (Fin (Module.finrank ℝ E4) × Fin (Module.finrank ℝ E4)),
      ‖HermitianSectionH2.secondDerivativeL2Linear I (a ji.1) (b ji.1)
        (ρ ji.1).contMDiff (ha ji.1) (hb ji.1)
        (EuclideanSpace.single ji.2.1 1) (EuclideanSpace.single ji.2.2 1)
        (toSection I _ ψ)‖)
  · exact fun _ => norm_nonneg _
  · exact SmoothH2Assembly.smoothEmbeddingH2_norm_le_H1_add_secondJets
      I s.metric ρ a b ha hb
  · exact exists_positiveSecondJetSum_H1_graph_bound s ρ a b ha hb

/-- The unaveraged finite sum of ALL defining-chart ordered second derivatives
has one bound chosen before the original smooth negative section. -/
theorem exists_negativeSecondJetSum_H1_graph_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ψ : Spin4.NegativeSmoothL2 Cₛ s.metric,
      (∑ ji : J × (Fin (Module.finrank ℝ E4) × Fin (Module.finrank ℝ E4)),
        ‖HermitianSectionH2.secondDerivativeL2Linear I (a ji.1) (b ji.1)
          (ρ ji.1).contMDiff (ha ji.1) (hb ji.1)
          (EuclideanSpace.single ji.2.1 1) (EuclideanSpace.single ji.2.2 1)
          (toSection I _ ψ)‖) ≤
        B * (‖smoothEmbeddingH1 I s.metric ρ a b ha hb ψ‖ +
          ‖smoothEmbeddingH1 I s.metric ρ a b ha hb (D₋ ψ)‖) := by
  apply Smoothability.DiracSmoothH2.exists_finite_sum_bound
  intro ji
  exact exists_negativeSecondCoordinate_H1_Dirac_bound s ρ a b ha hb
    (a ji.1) (b ji.1) ⟨ρ ji.1, (ρ ji.1).contMDiff⟩ (ha ji.1) (hb ji.1)
    (EuclideanSpace.single ji.2.1 1) (EuclideanSpace.single ji.2.2 1)
    (by simp) (by simp)

/-- A smooth elliptic estimate for the literal original minimal H2 norm.
This retains the actual positive Dirac image and its unchanged H1 norm. -/
theorem exists_negativeSmoothH2_H1_graph_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ψ : Spin4.NegativeSmoothL2 Cₛ s.metric,
      ‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ‖ ≤
        B * (‖smoothEmbeddingH1 I s.metric ρ a b ha hb ψ‖ +
          ‖smoothEmbeddingH1 I s.metric ρ a b ha hb (D₋ ψ)‖) := by
  apply Smoothability.DiracSmoothH2.exists_norm_bound_of_finite_sum
    (fun ψ => ‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ‖)
    (fun ψ => ‖smoothEmbeddingH1 I s.metric ρ a b ha hb ψ‖)
    (fun ψ => ‖smoothEmbeddingH1 I s.metric ρ a b ha hb (D₋ ψ)‖)
    (fun ψ => ∑ ji : J × (Fin (Module.finrank ℝ E4) × Fin (Module.finrank ℝ E4)),
      ‖HermitianSectionH2.secondDerivativeL2Linear I (a ji.1) (b ji.1)
        (ρ ji.1).contMDiff (ha ji.1) (hb ji.1)
        (EuclideanSpace.single ji.2.1 1) (EuclideanSpace.single ji.2.2 1)
        (toSection I _ ψ)‖)
  · exact fun _ => norm_nonneg _
  · exact SmoothH2Assembly.smoothEmbeddingH2_norm_le_H1_add_secondJets
      I s.metric ρ a b ha hb
  · exact exists_negativeSecondJetSum_H1_graph_bound s ρ a b ha hb

end Smoothability.SpinSpinCCompatibility
